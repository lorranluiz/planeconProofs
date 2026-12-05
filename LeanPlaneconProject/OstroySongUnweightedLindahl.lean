import LeanPlaneconProject.OstroySongLindahlWelfare
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators

/-! # Ostroy & Song (2006) — renormalização pela utilidade marginal da renda

    Reconciliamos a forma **ponderada** do equilíbrio de Lindahl (que emerge da
    dualidade do LP do planejador, onde o jogador `i` maximiza
    `w_i·v_i·z − p_i·z`) com a forma **não-ponderada** da Definição 1–2 (onde o
    jogador maximiza a utilidade líquida real `v_i·z − p_i·z`).

    O peso `w_i` é a **utilidade marginal da renda** do jogador `i`: dividindo o
    preço personalizado por `w_i`, a maximização ponderada
    `w_i·v_i·z − p_i·z = w_i·(v_i·z − (p_i/w_i)·z)` torna-se a maximização
    não-ponderada `v_i·z − (p_i/w_i)·z`. Na forma renormalizada, a condição do
    ofertante (`∑ p_i ≤ 0`) passa a ser ponderada por `w_i` (`∑ w_i·p_i ≤ 0`).

    Conteúdo:

    * `renormalizedPrice`: `p_i/w_i`;
    * `dot_renormalized`: `(p_i/w_i)·z = (p_i·z)/w_i`;
    * `UnweightedLindahlEquilibrium`: equilíbrio de Lindahl com utilidade líquida
      real (não ponderada) e condição do ofertante ponderada por `w_i`;
    * `unweightedLindahl_iff_weighted`: equivalência entre o equilíbrio ponderado
      (preços `p`) e o não-ponderado (preços `p/w`), para `w ≫ 0`. -/

namespace LeanPlaneconProject

namespace OstroySong

noncomputable section

/-- O preço renormalizado pela utilidade marginal da renda: `p_i/w_i`. -/
def renormalizedPrice {A : Type*} (w : Fin n → ℝ) (p : Fin n → A → ℝ) (i : Fin n) (a : A) : ℝ :=
  p i a / w i

/-- `dot` de preços renormalizados: `(p/w)·z = (p·z)/w` (para `w ≠ 0`). -/
lemma dot_renormalized {A : Type*} [Fintype A] (p : A → ℝ) (z : A → ℝ) (w : ℝ) (hw : w ≠ 0) :
    dot (fun a => p a / w) z = (dot p z) / w := by
  calc
    dot (fun a => p a / w) z = ∑ a : A, (p a / w) * z a := rfl
    _ = ∑ a : A, (p a * z a) / w := by
          apply Finset.sum_congr rfl
          intro a _
          field_simp [hw]
    _ = (∑ a : A, p a * z a) / w := by rw [← Finset.sum_div]
    _ = (dot p z) / w := rfl

/-- **Equilíbrio de Lindahl não-ponderado** (Definição 1–2, na forma com
    utilidades marginais da renda `w_i`): o jogador `i` maximiza a utilidade
    líquida real `v_i·z − p_i·z`, e a condição do ofertante é ponderada por
    `w_i` (`∑_i w_i·p_i(a) ≤ 0`). -/
def UnweightedLindahlEquilibrium {A : Type*} [Fintype A] (v : Fin n → A → ℝ) (w : Fin n → ℝ)
    (z : A → ℝ) (p : Fin n → A → ℝ) : Prop :=
  z ∈ Simplex A ∧
    (∀ i, ∀ z', z' ∈ Simplex A →
      payoff v z' i - dot (p i) z' ≤ payoff v z i - dot (p i) z) ∧
    (∀ a, (∑ i : Fin n, w i * p i a) ≤ 0) ∧
    (∀ i, dot (p i) z = 0)

/-- A utilidade líquida ponderada é `w_i` vezes a utilidade líquida não-ponderada
    com preços renormalizados: `w_i·v_i·z − p_i·z = w_i·(v_i·z − (p_i/w_i)·z)`. -/
lemma weighted_net_eq {A : Type*} [Fintype A] (v : Fin n → A → ℝ) (w : Fin n → ℝ)
    (p : Fin n → A → ℝ) (z : A → ℝ) (i : Fin n) (hw : w i ≠ 0) :
    w i * payoff v z i - dot (p i) z = w i * (payoff v z i - dot (renormalizedPrice w p i) z) := by
  have hdot : dot (renormalizedPrice w p i) z = (dot (p i) z) / w i := by
    simpa [renormalizedPrice] using dot_renormalized (p i) z (w i) hw
  rw [hdot, mul_sub, mul_div_cancel₀ _ hw]

/-- **Renormalização pela utilidade marginal da renda**: o equilíbrio de Lindahl
    ponderado (preços `p`, jogador maximiza `w_i·v_i·z − p_i·z`) equivale ao
    equilíbrio de Lindahl não-ponderado (preços `p/w`, jogador maximiza
    `v_i·z − p_i/w_i·z`), para `w ≫ 0`. O peso `w_i` é a utilidade marginal da
    renda do jogador `i`. -/
theorem unweightedLindahl_iff_weighted {A : Type*} [Fintype A]
    (v : Fin n → A → ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (z : A → ℝ) (p : Fin n → A → ℝ) :
    WeightedLindahlEquilibrium v w z p ↔ UnweightedLindahlEquilibrium v w z (renormalizedPrice w p) := by
  classical
  constructor
  · intro h
    rcases h with ⟨hz, hopt, hsupp, hzero⟩
    refine ⟨hz, ?_, ?_, ?_⟩
    · intro i z' hz'
      have hopt' := hopt i z' hz'
      have heq_z' := weighted_net_eq v w p z' i (hw i).ne'
      have heq_z := weighted_net_eq v w p z i (hw i).ne'
      rw [heq_z', heq_z] at hopt'
      exact le_of_mul_le_mul_left hopt' (hw i)
    · intro a
      have hsum : ∑ i : Fin n, w i * renormalizedPrice w p i a = ∑ i : Fin n, p i a := by
        apply Finset.sum_congr rfl
        intro i _
        exact mul_div_cancel₀ (p i a) (hw i).ne'
      rw [hsum]
      exact hsupp a
    · intro i
      change dot (fun a => p i a / w i) z = 0
      rw [dot_renormalized (p i) z (w i) (hw i).ne', hzero i, zero_div]
  · intro h
    rcases h with ⟨hz, hopt, hsupp, hzero⟩
    refine ⟨hz, ?_, ?_, ?_⟩
    · intro i z' hz'
      have hopt' := hopt i z' hz'
      have heq_z' := weighted_net_eq v w p z' i (hw i).ne'
      have heq_z := weighted_net_eq v w p z i (hw i).ne'
      calc
        w i * payoff v z' i - dot (p i) z'
          = w i * (payoff v z' i - dot (renormalizedPrice w p i) z') := heq_z'
        _ ≤ w i * (payoff v z i - dot (renormalizedPrice w p i) z) :=
            mul_le_mul_of_nonneg_left hopt' (hw i).le
        _ = w i * payoff v z i - dot (p i) z := heq_z.symm
    · intro a
      have hsum : ∑ i : Fin n, w i * renormalizedPrice w p i a = ∑ i : Fin n, p i a := by
        apply Finset.sum_congr rfl
        intro i _
        exact mul_div_cancel₀ (p i a) (hw i).ne'
      have hsupp' := hsupp a
      rw [hsum] at hsupp'
      exact hsupp'
    · intro i
      have hq : dot (fun a => p i a / w i) z = 0 := by
        simpa [renormalizedPrice] using hzero i
      rw [dot_renormalized (p i) z (w i) (hw i).ne'] at hq
      field_simp [(hw i).ne'] at hq
      simpa using hq

end

end OstroySong

end LeanPlaneconProject
