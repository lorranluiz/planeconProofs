import Mathlib.Tactic

/-! # A máquina de estados da cadeia de demandas (Artigo 1, Seção III)

    Formaliza a **máquina de estados de seis estágios** que governa cada ordem de
    fornecimento, exatamente como descrita no artigo *Planificação Econômica
    Direta* (HTML), Seção III.

    Conteúdo:

    * `State` e `Action`: os seis estados (`s₁`…`s₆`) e as cinco ações;
    * `δ`: a função de transição (as 5 transições ativas; nos pares não
      especificados, no-op — mera totalização, não é matemática nova);
    * `IsTerminal`: estados terminais `s₅` (horas liberadas) e `s₆` (recusada);
    * `releaseValue`: o **handshake** — horas liberadas (`q·t`) somente no estado
      `s₅`, após a confirmação de recebimento (`s₃ → s₄`);
    * `winningBid`: o **leilão** — o menor lance em horas vence. -/

namespace LeanPlaneconProject

namespace StateMachine

noncomputable section

/-! ## Estados, ações e transições -/

/-- Os seis estados de uma ordem de fornecimento. -/
inductive State where
  | solicitada
  | aceitaProducao
  | produzidaEnviada
  | recebida
  | horasLiberadas
  | recusada
  deriving DecidableEq

/-- As cinco ações (transições ativas) da máquina de estados. -/
inductive Action where
  | aceitar
  | recusar
  | enviar
  | confirmar
  | liberar
  deriving DecidableEq

/-- A função de transição `δ` (as 5 transições ativas do artigo; nos demais pares
    `(s, a)`, a máquina permanece no estado `s`). -/
def δ : State → Action → State
  | State.solicitada, Action.aceitar => State.aceitaProducao
  | State.solicitada, Action.recusar => State.recusada
  | State.aceitaProducao, Action.enviar => State.produzidaEnviada
  | State.produzidaEnviada, Action.confirmar => State.recebida
  | State.recebida, Action.liberar => State.horasLiberadas
  | s, _ => s

/-- Estados terminais: `s₅` (horas liberadas) e `s₆` (recusada). -/
def IsTerminal : State → Prop
  | State.horasLiberadas => True
  | State.recusada => True
  | _ => False

/-! ## O handshake (horas liberadas somente após confirmação) -/

/-- Valor liberado de uma ordem em função do estado: `q·t` apenas no estado
    `s₅` (horas liberadas), e `0` em qualquer outro estado. Este é o
    **handshake** `s₃ → s₄ → s₅`: a remuneração só é destravada pela confirmação
    de recebimento. -/
def releaseValue (q t : ℝ) : State → ℝ
  | State.horasLiberadas => q * t
  | _ => 0

/-- Fora do estado `s₅`, nenhuma hora é liberada. -/
lemma releaseValue_eq_zero_of_not_released (q t : ℝ) (σ : State) (h : σ ≠ State.horasLiberadas) :
    releaseValue q t σ = 0 := by
  cases σ
  · simp [releaseValue]
  · simp [releaseValue]
  · simp [releaseValue]
  · simp [releaseValue]
  · exfalso; exact h rfl
  · simp [releaseValue]

/-! ## O leilão (o menor lance vence) -/

/-- O **lance vencedor** de um leilão (`f = 0`): o mínimo dos lances em horas. -/
def winningBid {n : ℕ} (bids : Fin n → ℝ) : ℝ :=
  sInf (Set.range bids)

/-- O lance vencedor é o menor: `winningBid ≤ bids i` para todo fornecedor `i`. -/
lemma winningBid_le {n : ℕ} (bids : Fin n → ℝ) (i : Fin n) :
    winningBid bids ≤ bids i := by
  dsimp [winningBid]
  exact csInf_le (Set.finite_range bids).bddBelow ⟨i, rfl⟩

end

end StateMachine

end LeanPlaneconProject
