import LeanPlaneconProject.SeparatingHyperplane
import LeanPlaneconProject.StrongDuality
import LeanPlaneconProject.ComplementarySlackness
import LeanPlaneconProject.FundamentalTheoremLP
import LeanPlaneconProject.WelfareTheorems
import LeanPlaneconProject.OstroySong
import LeanPlaneconProject.LeontiefModel
import LeanPlaneconProject.DemandChain
import LeanPlaneconProject.StateMachine
import LeanPlaneconProject.DynamicClosure

open scoped BigOperators Matrix
open Filter

/-! # Unificação: os dois artigos como aplicação do Hiperplano Separador e da Dualidade de PL

    Este módulo amarra as duas formalizações (Ostroy–Song e os artigos de
    planificação) sobre a **mesma espinha matemática**:

    ```
    Hiperplano Separador (guarda-chuva)
      ├─ caso geral (economia de troca): EconCSLib `second_welfare_theorem`
      │     (via `geometric_hahn_banach_open_point` — o Hiperplano Separador);
      └─ caso linear (poliedral): Farkas → Dualidade Forte → Complementaridade → FTLP
            ├─ Ostroy–Song (Lindahl): `weightedMax_of_efficient` já usa o hiperplano;
            └─ Leontief (ODV): o preço-suporte é o dual da PL (`leontief_odv_dual_via_cs`).
    ```

    **Por que a planificação "responde melhor" (âncoras conceituais, formalizadas):**

    * **IC nativa**: Ostroy–Song precisa do equilíbrio correlacionado porque o
      equilíbrio de Lindahl "não é incentivo-compatível"; a máquina de estados da
      planificação *já embute* o incentivo (o handshake libera `q·t` só em `s₅`).
    * **Sem monopólio**: o Teorema 3 de Ostroy–Song (monopólio ⟹ pior CE) é uma
      patologia de mercado; o leilão da planificação (menor lance vence) é o
      "mediador competitivo" que o próprio Ostroy–Song descreve — sem monopolista.
    * **Pesos determinados**: Ostroy–Song renormaliza os pesos λ (utilidade marginal
      da renda, arbitrária); os ODVs da planificação são objetivamente determinados
      (`(I−A)ᵀλ = t`, valor-trabalho).
    * **Mediador competitivo nativo**: o abstract de Ostroy–Song distingue "mediador
      com concorrência ⟹ Lindahl" vs "mediador sem substitutos ⟹ monopólio"; o leilão
      + máquina de estados realizam o primeiro **sem dinheiro**. -/

namespace LeanPlaneconProject

namespace Unification

open OstroySong Leontief DemandChain StateMachine DynamicClosure

noncomputable section

/-! ## A espinha: Hiperplano Separador e o caso linear (Farkas)

    **Fato clássico (documentado; prova formal adiada)**: no caso linear/poliedral,
    o *Lema de Farkas* e o *Teorema do Hiperplano Separador* são equivalentes — a
    "existência de certificado dual" (Farkas) e a "existência de preço-suporte"
    (hiperplano) são o mesmo fato matemático. Por isso o 2º Teorema do Bem-Estar da
    EconCSLib (que usa `geometric_hahn_banach_open_point`) e a nossa espinha
    (`Farkas → Dualidade Forte → Complementaridade → FTLP`) descrevem, no caso
    linear, exatamente a mesma coisa. -/

/-! ## Ostroy–Song é aplicação direta do Hiperplano Separador -/

/-- **O preço-suporte (2º teorema do bem-estar, caso linear)**: todo resultado
    eficiente (Pareto-ótimo) é suportado por pesos não-negativos não-nulos. É
    exatamente a mesma aplicação do Hiperplano Separador que a EconCSLib usa no
    `second_welfare_theorem` — aqui especializada ao conjunto linear/poliedral dos
    payoffs. -/
theorem supporting_price_of_efficient {n : ℕ} {A : Type*} [Fintype A] (hn : Nonempty (Fin n))
    (v : Fin n → A → ℝ) (z : A → ℝ) (hz : Efficient v z) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧ WeightedMax v w z :=
  weightedMax_of_efficient hn v z hz

/-! ## Leontief/ODV é o caso linear (o dual da PL) -/

/-- O **ODV de Leontief** (`(I−A)ᵀλ = t`) é o preço-suporte do ótimo de produção,
    obtido do **mesmo** teorema que o Lema 3 de Ostroy–Song usa:
    `complementary_slackness_de_dualidade_forte`. Isto mostra formalmente que o
    "valor-trabalho" da planificação é literalmente o dual da PL do planejador. -/
theorem leontief_odv_dual_via_cs {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (t y : Fin n → ℝ)
    [Invertible (leontiefMatrix a)]
    (ht : ∀ i, 0 ≤ t i)
    (hinv : ∀ i j, 0 ≤ (⅟(leontiefMatrix a)) i j)
    (hprod : ∀ i, 0 ≤ (⅟(leontiefMatrix a) *ᵥ y) i)
    (hpos : ∀ i, (⅟(leontiefMatrix a) *ᵥ y) i ≠ 0) :
    ∃ u : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧ ∀ i, u i = t i + ∑ k : Fin n, u k * a k i := by
  let x : Fin n → ℝ := ⅟(leontiefMatrix a) *ᵥ y
  have hIAx : leontiefMatrix a *ᵥ x = y := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]
  have hxA : ∀ i, y i ≤ (leontiefMatrix a *ᵥ x) i := by
    intro i
    rw [hIAx]
  have hxnn : ∀ i, 0 ≤ x i := hprod
  have hfeas_leontief : ∀ z : Fin n → ℝ, (∀ i, y i ≤ (leontiefMatrix a *ᵥ z) i) →
      (∀ i, 0 ≤ z i) → LeontiefFeasible a y z := by
    intro z hzfeas hznn
    refine ⟨?_, hznn⟩
    intro i
    have hIAz : (leontiefMatrix a *ᵥ z) i = z i - ∑ j : Fin n, a i j * z j := by
      dsimp [leontiefMatrix]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    have hz : y i ≤ z i - ∑ j : Fin n, a i j * z j := by
      have h := hzfeas i
      rw [hIAz] at h
      exact h
    linarith
  have hx_opt : ∀ z : Fin n → ℝ, (∀ i, y i ≤ (leontiefMatrix a *ᵥ z) i) →
      (∀ i, 0 ≤ z i) → ∑ i : Fin n, t i * x i ≤ ∑ i : Fin n, t i * z i := by
    intro z hzfeas hznn
    simpa [x] using
      (leontief_optimal_value_lower_bound t a y ht hinv) z (hfeas_leontief z hzfeas hznn)
  obtain ⟨u, hu_du, _hu_row, hu_col⟩ :=
    complementary_slackness_de_dualidade_forte (leontiefMatrix a) y t hxA hxnn hx_opt
  refine ⟨u, hu_du.1, ?_⟩
  intro i
  have hIA : (∑ k : Fin n, u k * (leontiefMatrix a) k i) = u i - ∑ k : Fin n, u k * a k i := by
    dsimp [leontiefMatrix]
    simp only [Matrix.one_apply]
    calc
      (∑ x : Fin n, u x * ((if x = i then 1 else 0) - a x i))
        = ∑ x : Fin n, (u x * (if x = i then 1 else 0) - u x * a x i) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [mul_sub]
      _ = (∑ x : Fin n, u x * (if x = i then 1 else 0)) - ∑ x : Fin n, u x * a x i := by
            rw [Finset.sum_sub_distrib]
      _ = u i - ∑ x : Fin n, u x * a x i := by
            congr 1
            rw [Finset.sum_eq_single i]
            · simp
            · intro x _ hxi; simp [hxi]
            · intro hi; simp at hi
  have hcol : (t i - (u i - ∑ k : Fin n, u k * a k i)) * x i = 0 := by
    simpa [hIA] using hu_col i
  have hx_ne : x i ≠ 0 := hpos i
  have ht_eq : t i - (u i - ∑ k : Fin n, u k * a k i) = 0 := by
    exact (mul_eq_zero.mp hcol).resolve_right hx_ne
  linarith

/-! ## Leilão competitivo (sem monopólio) e convergência -/

/-- O **leilão** seleciona o menor lance (competição perfeita, sem mark-up) — o
    oposto do monopolista de Ostroy–Song (Teorema 3), que impõe `(1+β)·maxPrice`.
    Aqui, o "mediador com concorrência" de Ostroy–Song é nativo, sem preço. -/
theorem auction_minimizes {n : ℕ} (bids : Fin n → ℝ) (i : Fin n) :
    winningBid bids ≤ bids i :=
  winningBid_le bids i

/- A dinâmica monotônica da máquina de estados (Eq. 14) faz `H` convergir
   (teorema de convergência monótona), levando o gap `e(t)` a zero sob escolha
   informada de `J`. É o análogo competitivo — sem monopolista — do resultado de
   Ostroy–Song. (A convergência e o fechamento do gap já estão em
   `DynamicClosure` e `DemandChainConvergence`.) -/

end

end Unification

end LeanPlaneconProject
