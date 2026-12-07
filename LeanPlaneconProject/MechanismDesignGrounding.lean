import EconCSLib.MechanismDesign.Auction.MechBasic
import EconCSLib.MechanismDesign.Auction.AuctionBasic
import EconCSLib.GameTheory.StrategicGame.Basic
import EconCSLib.GameTheory.StrategicGame.Dominance
import LeanPlaneconProject.StateMachine
import LeanPlaneconProject.DynamicClosure
import Mathlib.Tactic
import Mathlib.Topology.Order.MonotoneConvergence

open scoped BigOperators Matrix
open Filter

/-! # Grounding da máquina de estados no *mechanism design*

    Este módulo fundamenta os **três componentes** da máquina de estados
    (`StateMachine.lean`) como mecanismos já conhecidos da literatura de *mechanism
    design*, reusando a biblioteca EconCSLib (`Mechanism`, `IsDSIC`, `IsExPostIR`,
    `IsWeaklyDominant`, `MechanismWithTransfers`):

    1. **Escrow (pagamento contingente à confirmação)** — o *handshake* `s₃ → s₄ →
       s₅` libera `q·t` horas somente após a confirmação de recebimento. É o
       mecanismo de escrow/pagamento-contingente (Witkowski–Seuken–Parkes; DvP).
       Formalizamos a propriedade "sem entrega confirmada não há pagamento" e que
       **entregar domina fracamente reter** (a "IC nativa" apontada em
       `Unification.lean`).

    2. **Leilão reverso de Vickrey** — o "menor lance vence". Formalizamos o leilão
       de **procurement** em que o vencedor (menor custo em horas) recebe o
       **segundo menor** lance: prova-se `mechanism_isDSIC` (reportar o custo
       verdadeiro é estratégia fracamente dominante), espelhando `Vickrey.lean` da
       EconCSLib. (O "menor lance vence e paga o próprio lance" seria primeiro preço
       reverso — *não* DSIC, cf. `FirstPrice.lean`; o Vickrey reverso resolve a
       ambiguidade da regra de pagamento do artigo.)

    3. **Tâtonnement dirigido por preços** — o leilão "reduz `H` ao longo do tempo"
       (Eq. 14). Formalizamos um operador de ajuste (nunca aumenta, nunca nega) e
       provamos que a iteração converge, reusando a convergência monotônica de
       `DynamicClosure`.

    A **mediação / equilíbrio correlacionado** (a quarta âncora, o coração de
    Ostroy–Song) é formalizada no módulo `CorrelatedEquilibrium.lean`: o CE geral
    (Aumann), `nash_iff_pointMass_ce`, a convexidade do conjunto de CEs (o mediador
    mistura), e a ponte `correlatedEquilibrium_iff_isCE` que identifica o CE de
    Ostroy–Song ao CE geral do jogo retangular. -/

namespace LeanPlaneconProject

namespace MechanismDesignGrounding

open StateMachine

noncomputable section

/-! ## 1. Escrow — pagamento contingente à confirmação de entrega

    O escrow libera `q·t` horas **somente** se o fornecedor entregou **e** o
    comprador confirmou. Isto é exatamente `releaseValue` avaliada no único estado
    (`horasLiberadas`) alcançável pelo handshake `confirmar → liberar`. -/

/-- O pagamento contingente: `q·t` horas sse `delivered ∧ confirmed`, senão `0`. -/
def escrowPayment (q t : ℝ) (delivered confirmed : Bool) : ℝ :=
  if delivered ∧ confirmed then q * t else 0

/-- O estado da máquina correspondente a um par (entrega, confirmação): `s₅` só
    quando ambos são verdadeiros. -/
def escrowState (delivered confirmed : Bool) : State :=
  if delivered ∧ confirmed then State.horasLiberadas else State.solicitada

/-- **Ponte com a máquina de estados**: o pagamento contingente é exatamente o
    `releaseValue` da máquina, avaliado no estado alcançável. -/
lemma escrowPayment_eq_releaseValue (q t : ℝ) (d c : Bool) :
    escrowPayment q t d c = releaseValue q t (escrowState d c) := by
  cases d <;> cases c <;> simp [escrowPayment, escrowState, releaseValue]

/-- **Sem entrega não há pagamento** (anti-trabalho-fantasma): retendo, o
    fornecedor recebe `0`, qualquer que seja a confirmação. -/
lemma escrowPayment_no_delivery (q t : ℝ) (c : Bool) :
    escrowPayment q t false c = 0 := by
  simp [escrowPayment]

/-- **Sem confirmação não há pagamento**: mesmo entregando, sem a confirmação do
    comprador o fornecedor recebe `0`. -/
lemma escrowPayment_no_confirmation (q t : ℝ) (d : Bool) :
    escrowPayment q t d false = 0 := by
  simp [escrowPayment]

/-- **Pagamento integral** mediante entrega confirmada. -/
lemma escrowPayment_full (q t : ℝ) :
    escrowPayment q t true true = q * t := by
  simp [escrowPayment]

/-- O pagamento contingente é sempre não-negativo (para `q, t ≥ 0`). -/
lemma escrowPayment_nonneg (q t : ℝ) (hq : 0 ≤ q) (ht : 0 ≤ t) (d c : Bool) :
    0 ≤ escrowPayment q t d c := by
  cases d <;> cases c <;> simp [escrowPayment, mul_nonneg hq ht]

/-- O **jogo do escrow**: dois agentes (`0` = fornecedor, `1` = comprador), cada um
    com ação em `Bool`; o fornecedor recebe o pagamento contingente e o comprador o
    transfere. A ação "entregar" do fornecedor é `true`. -/
def escrowGame (q t : ℝ) : StrategicGame (Fin 2) ℝ where
  strategy := fun _ => Bool
  payoff r i := if i = 0 then escrowPayment q t (r 0) (r 1) else -escrowPayment q t (r 0) (r 1)

/-- **A "IC nativa" do escrow**: para o fornecedor, "entregar" (`true`) domina
    fracamente "reter" (`false`) — nunca se perde entregando, e reter dá `0`. -/
theorem escrow_deliver_dominates (q t : ℝ) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    IsWeaklyDominant (escrowGame q t) 0 true := by
  intro s' σ
  simp [escrowGame, StrategicGame.deviate]
  cases s'
  · rw [escrowPayment_no_delivery q t (σ 1)]
    exact escrowPayment_nonneg q t hq ht true (σ 1)
  · exact le_rfl

/-! ## 2. Leilão reverso de Vickrey (procurement)

    O leilão seleciona o **menor** lance em horas (custo) como vencedor, e paga ao
    vencedor o **segundo menor** lance. Provamos que reportar o custo verdadeiro é
    estratégia fracamente dominante — o análogo reverso do `Vickrey.lean` da
    EconCSLib (`SecondPrice.mechanism_isDSIC`). -/

section ReverseAuction

set_option linter.unusedSectionVars false

variable {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I]

namespace ReverseAuction

variable (b : I → ℝ)

/-- O menor lance (custo) do perfil. -/
def minBid : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty b

/-- Existe um licitante cujo lance é o menor. -/
lemma exists_minBid : ∃ i : I, b i = minBid b := by
  obtain ⟨i, _, h2⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty b
  exact ⟨i, symm h2⟩

/-- O licitante com o menor lance. -/
def argminBid : I := Classical.choose (exists_minBid b)

/-- O lance do argmin é o menor lance. -/
lemma argminBid_eq_minBid : b (argminBid b) = minBid b :=
  Classical.choose_spec (exists_minBid b)

/-- Todo lance é ≥ o lance do argmin. -/
lemma minBid_le_bid (j : I) : b (argminBid b) ≤ b j := by
  rw [argminBid_eq_minBid b]
  exact Finset.inf'_le b (Finset.mem_univ j)

/-- Se `i` é estritamente o menor, `i` é o argmin. -/
lemma eq_argminBid_of_strict_min (i : I) (h : ∀ j, j ≠ i → b i < b j) :
    i = argminBid b := by
  contrapose! h
  exact ⟨argminBid b, h.symm, minBid_le_bid b i⟩

/-- O menor lance excluindo `i`. -/
def minBidExcluding (i : I) : ℝ :=
  (Finset.univ.erase i).inf' Finset.univ_nontrivial.erase_nonempty b

/-- O menor de todos é ≤ o menor excluindo um licitante. -/
lemma minBid_le_minBidExcluding (i : I) : minBid b ≤ minBidExcluding b i := by
  dsimp [minBid, minBidExcluding]
  apply Finset.inf'_mono b
  exact Finset.subset_univ _

/-- Se `i` não é o argmin, excluir `i` não muda o menor lance. -/
lemma minBidExcluding_eq_minBid_of_not_argmin {i : I} (h : i ≠ argminBid b) :
    minBidExcluding b i = minBid b := by
  apply le_antisymm
  · rw [← argminBid_eq_minBid b]
    exact Finset.inf'_le b (Finset.mem_erase_of_ne_of_mem h.symm (Finset.mem_univ _))
  · exact minBid_le_minBidExcluding b i

/-- Mudar o lance de `i` não muda o menor lance entre os demais. -/
lemma minBidExcluding_update_self (i : I) (bi : ℝ) :
    minBidExcluding (Function.update b i bi) i = minBidExcluding b i := by
  dsimp [minBidExcluding]
  apply Finset.inf'_congr _ rfl
  intro j hj
  simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- O vencedor (menor lance). -/
def winner (b : I → ℝ) : I := argminBid b

/-- O segundo menor lance (menor excluindo o vencedor). -/
def secondLowest (b : I → ℝ) : ℝ := minBidExcluding b (winner b)

/-- O lance do vencedor é ≤ o segundo menor lance. -/
lemma bid_winner_le_secondLowest (b : I → ℝ) : b (winner b) ≤ secondLowest b := by
  dsimp [secondLowest, winner]
  calc b (argminBid b)
      = minBid b := argminBid_eq_minBid b
    _ ≤ minBidExcluding b (argminBid b) := minBid_le_minBidExcluding b (argminBid b)

/-- Utilidade do licitante `i` no leilão reverso de Vickrey: se vence, recebe o
    segundo menor lance menos o custo verdadeiro; senão, `0`. -/
def utility (c b : I → ℝ) (i : I) : ℝ :=
  if i = winner b then secondLowest b - c i else 0

variable {c : I → ℝ}

/-- Se `i` vence, sua utilidade é `secondLowest b - c i`. -/
lemma utility_winner {b : I → ℝ} {i : I} (h : i = winner b) :
    utility c b i = secondLowest b - c i := if_pos h

/-- Se `i` não vence, sua utilidade é `0`. -/
lemma utility_loser {b : I → ℝ} {i : I} (h : i ≠ winner b) :
    utility c b i = 0 := if_neg h

/-- Reportar o custo verdadeiro dá utilidade não-negativa. -/
lemma utility_nonneg {b : I → ℝ} {i : I} (htruth : b i = c i) :
    0 ≤ utility c b i := by
  rcases eq_or_ne i (winner b) with rfl | hne
  · rw [utility_winner rfl, sub_nonneg]
    rw [← htruth]
    exact bid_winner_le_secondLowest b
  · simp [utility_loser hne]

/-- **Teorema de Vickrey reverso**: reportar o custo verdadeiro domina qualquer
    outro lance. -/
theorem cost_is_dominant (c : I → ℝ) (i : I) (b : I → ℝ) :
    utility c b i ≤ utility c (Function.update b i (c i)) i := by
  have key : minBidExcluding (Function.update b i (c i)) i = minBidExcluding b i :=
    minBidExcluding_update_self b i (c i)
  by_cases h1 : i = winner b
  · rw [utility_winner h1]
    by_cases h2 : i = winner (Function.update b i (c i))
    · rw [utility_winner h2, sub_le_sub_iff_right]
      show secondLowest b ≤ secondLowest (Function.update b i (c i))
      simp only [secondLowest, ← h1, ← h2, key, le_refl]
    · rw [utility_loser h2, sub_nonpos]
      show secondLowest b ≤ c i
      rw [secondLowest, ← h1]
      set b' := Function.update b i (c i)
      have hb'i : b' i = c i := Function.update_self i (c i) b
      calc minBidExcluding b i
          = minBidExcluding b' i := key.symm
        _ = minBid b' := minBidExcluding_eq_minBid_of_not_argmin (b := b') h2
        _ = b' (argminBid b') := (argminBid_eq_minBid b').symm
        _ ≤ b' i := minBid_le_bid b' i
        _ = c i := hb'i
  · rw [utility_loser h1]
    exact utility_nonneg (Function.update_self i (c i) b)

/-- O leilão reverso como jogo estratégico. -/
def game (c : I → ℝ) : StrategicGame I ℝ where
  strategy := fun _ => ℝ
  payoff b i := utility c b i

/-- **Vickrey reverso** (forma de jogo): reportar o custo verdadeiro é fracamente
    dominante. -/
theorem truthful_weakly_dominant (c : I → ℝ) (i : I) :
    IsWeaklyDominant (game c) i (c i) := by
  intro s' b
  simpa [game, StrategicGame.deviate, Function.update_idem] using
    cost_is_dominant c i (StrategicGame.deviate b i s')

/-- O leilão reverso como `MechanismWithTransfers` da EconCSLib: alocação = vencedor;
    pagamento = segundo menor lance para o vencedor, `0` para os demais. -/
def mechanism : MechanismWithTransfers I (fun _ => ℝ) I ℝ where
  allocationRule b := winner b
  paymentRule b i := if i = winner b then secondLowest b else 0

/-- `game c` é o jogo induzido pelo mecanismo, com utilidade
    `pay i - cst i` (pagamento recebido menos custo). -/
lemma game_eq_toStrategicGame (c : I → ℝ) :
    game c = mechanism.toStrategicGame
      (fun (w : I) (pay : I → ℝ) (cst : I → ℝ) (i : I) => if i = w then pay i - cst i else 0)
      c := by
  unfold game mechanism MechanismWithTransfers.toStrategicGame
  congr 1
  funext b i
  simp [utility, winner, secondLowest]
  split_ifs <;> rfl

/-- **Vickrey reverso** (forma de mecanismo): o leilão reverso de Vickrey é
    DSIC. -/
theorem mechanism_isDSIC :
    mechanism.isDSIC
      (fun (w : I) (pay : I → ℝ) (cst : I → ℝ) (i : I) => if i = w then pay i - cst i else 0) := by
  intro c i
  convert truthful_weakly_dominant c i using 1
  exact (game_eq_toStrategicGame c).symm

end ReverseAuction

end ReverseAuction

/-! ## Ponte: `winningBid` (sInf) ≡ `minBid` (Finset.inf')

    A `winningBid` da máquina de estados é definida como `sInf (range bids)`; a
    `minBid` do leilão reverso é o `Finset.inf'` sobre `univ`. Sobre um conjunto
    finito não-vazio, o ínfimo é o mínimo (atingido), logo coincidem. -/

lemma winningBid_eq_minBid {n : ℕ} (bids : Fin n → ℝ) [Nontrivial (Fin n)] :
    StateMachine.winningBid bids = ReverseAuction.minBid bids := by
  dsimp [StateMachine.winningBid, ReverseAuction.minBid]
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · exact Set.range_nonempty bids
  · intro a ha
    rcases ha with ⟨i, rfl⟩
    exact Finset.inf'_le bids (Finset.mem_univ i)
  · intro w hw
    refine ⟨ReverseAuction.minBid bids, ?_, hw⟩
    exact ⟨ReverseAuction.argminBid bids, ReverseAuction.argminBid_eq_minBid bids⟩

/-- O menor lance é não-negativo se todos os lances são não-negativos. -/
lemma winningBid_nonneg {n : ℕ} (bids : Fin n → ℝ) (hb : ∀ i, 0 ≤ bids i)
    (hn : Nonempty (Fin n)) : 0 ≤ StateMachine.winningBid bids := by
  dsimp [StateMachine.winningBid]
  apply le_csInf
  · exact Set.range_nonempty bids
  · intro a ha
    rcases ha with ⟨i, rfl⟩
    exact hb i

/-! ## 3. Tâtonnement dirigido por preços

    O leilão "reduz `H` ao longo do tempo" (Eq. 14 do artigo). Modelamos um
    **operador de ajuste** `T : ℝ → ℝ` que nunca aumenta o nível (`T H ≤ H`) e
    preserva a não-negatividade (`0 ≤ H → 0 ≤ T H`), e provamos que a iteração
    `T^[k] H₀` converge — o análogo formal do tâtonnement que, na Rota A de
    `DynamicClosure`, era apenas a convergência monotônica do gap. -/

/-- Um operador de tâtonnement: não-aumentante e que preserva a não-negatividade. -/
def TatonnementOperator (T : ℝ → ℝ) : Prop :=
  (∀ H : ℝ, T H ≤ H) ∧ (∀ H : ℝ, 0 ≤ H → 0 ≤ T H)

/-- O passo de tâtonnement dirigido pelo leilão: o novo nível é o mínimo do nível
    atual e do menor lance em horas. -/
def auctionStep {n : ℕ} (H : ℝ) (bids : Fin n → ℝ) : ℝ :=
  min H (StateMachine.winningBid bids)

/-- O passo de leilão é um operador de tâtonnement (para lances não-negativos). -/
lemma auctionStep_tatonnement {n : ℕ} (bids : Fin n → ℝ) (hn : Nonempty (Fin n))
    (hb : ∀ i, 0 ≤ bids i) :
    TatonnementOperator (fun H => auctionStep H bids) := by
  constructor
  · intro H
    exact min_le_left H (StateMachine.winningBid bids)
  · intro H hH
    exact le_min hH (winningBid_nonneg bids hb hn)

/-- A iteração de um operador de tâtonnement a partir do nível inicial `H₀`. -/
def tatonnementSeq (T : ℝ → ℝ) (H₀ : ℝ) : ℕ → ℝ
  | 0 => H₀
  | n + 1 => T (tatonnementSeq T H₀ n)

/-- **Convergência do tâtonnement**: partindo de um nível não-negativo, a iteração
    de um operador de tâtonnement é monótona (não-crescente) e limitada por baixo,
    logo converge. -/
theorem tatonnement_converges (T : ℝ → ℝ) (hT : TatonnementOperator T) (H₀ : ℝ) (h0 : 0 ≤ H₀) :
    ∃ Hlim : ℝ, Tendsto (tatonnementSeq T H₀) atTop (nhds Hlim) := by
  have hsucc : ∀ k : ℕ, tatonnementSeq T H₀ (k + 1) ≤ tatonnementSeq T H₀ k := by
    intro k
    simpa [tatonnementSeq] using (hT.1 (tatonnementSeq T H₀ k))
  have hanti : Antitone (tatonnementSeq T H₀) := antitone_nat_of_succ_le hsucc
  have hnn : ∀ k : ℕ, 0 ≤ tatonnementSeq T H₀ k := by
    intro k
    induction k with
    | zero => simpa [tatonnementSeq] using h0
    | succ k ih =>
        simpa [tatonnementSeq] using (hT.2 (tatonnementSeq T H₀ k)) ih
  rcases tendsto_atTop_of_antitone hanti with hbot | ⟨l, hl⟩
  · exfalso
    have hle : ∀ᶠ t in atTop, tatonnementSeq T H₀ t ≤ (-1 : ℝ) := (tendsto_atBot.mp hbot) (-1)
    have hgt : ∀ᶠ t in atTop, (-1 : ℝ) < tatonnementSeq T H₀ t :=
      Eventually.of_forall (fun t => lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (hnn t))
    rcases (hle.and hgt).exists with ⟨t, hle_t, hgt_t⟩
    exact (not_lt_of_ge hle_t) hgt_t
  · exact ⟨l, hl⟩

/-- A iteração de tâtonnement é **não-crescente** (a forma da Eq. 14), qualquer
    que seja o operador de tâtonnement. -/
lemma tatonnement_nonincreasing (T : ℝ → ℝ) (hT : TatonnementOperator T) (H₀ : ℝ) :
    DynamicClosure.Nonincreasing (tatonnementSeq T H₀) := by
  intro t
  simpa [tatonnementSeq] using (hT.1 (tatonnementSeq T H₀ t))

/-! ## Síntese e ancoragem em `Unification.lean`

    Os três mecanismos recompõem a espinha de `Unification.lean`:
    * o **escrow** (`escrow_deliver_dominates`) é a "IC nativa" que dispensa o
      equilíbrio correlacionado de Ostroy–Song;
    * o **leilão reverso de Vickrey** (`mechanism_isDSIC`) é o "mediador
      competitivo" sem monopolista (contrastando com o Teorema 3 de Ostroy–Song);
    * o **tâtonnement** (`tatonnement_converges`) é a dinâmica que leva o gap a
      fechar, no lugar da renormalização arbitrária dos pesos `λ` de Ostroy–Song.

    (A quarta âncora — mediação / equilíbrio correlacionado — é o CE geral de
    Aumann, formalizado em `CorrelatedEquilibrium.lean`, com a ponte
    `correlatedEquilibrium_iff_isCE` para Ostroy–Song.) -/

end

end MechanismDesignGrounding

end LeanPlaneconProject
