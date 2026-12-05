import EconCSLib.Math.LinearAlgebra.Farkas

open Finset BigOperators EconCSLib.LinearAlgebra

set_option linter.unusedSectionVars false

/-! # Dualidade Forte de Programação Linear (a partir do Lema de Farkas)

    Par primal/dual na forma padrão, sobre um corpo linearmente ordenado `𝕜`:

      Primal P:  min ⟨c, x⟩  s.a.  A x ≥ b  e  x ≥ 0
      Dual   D:  max ⟨u, b⟩  s.a.  uᵀA ≤ c  e  u ≥ 0

    Provamos a direção "difícil" da dualidade forte usando o `farkas_lemma`
    da EconCSLib: se o primal é viável e limitado inferiormente por `d`,
    então existe um `u` dual-viável com `⟨u, b⟩ ≥ d`. -/

namespace LeanPlaneconProject

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

/-- Viabilidade primal: `∃ x, A x ≥ b ∧ x ≥ 0`. -/
def PrimalFeasible (A : I → Fin n → 𝕜) (b : I → 𝕜) : Prop :=
  ∃ x : Fin n → 𝕜, (∀ i, b i ≤ ∑ j, A i j * x j) ∧ (∀ j, 0 ≤ x j)

/-- Viabilidade dual de `u`: `u ≥ 0 ∧ uᵀA ≤ c`. -/
def DualFeasible (A : I → Fin n → 𝕜) (c : Fin n → 𝕜) (u : I → 𝕜) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ j, ∑ i, u i * A i j ≤ c j)

/-! ### Sistema aumentado

    Acrescentamos as restrições de não-negatividade `x_j ≥ 0` como linhas
    unitárias ao sistema `A x ≥ b`. O índice de linha passa a ser `I ⊕ Fin n`. -/

/-- Índice de linha do sistema aumentado. -/
abbrev DualAugRow (I : Type*) (n : ℕ) : Type _ := I ⊕ Fin n

/-- Matriz aumentada: linhas de `A` + linhas unitárias `x_{j'} ≥ 0`. -/
def dualAugA (A : I → Fin n → 𝕜) : DualAugRow I n → Fin n → 𝕜
  | Sum.inl i, j => A i j
  | Sum.inr j', j => if j = j' then 1 else 0

/-- Lado direito do sistema aumentado. -/
def dualAugB (b : I → 𝕜) : DualAugRow I n → 𝕜
  | Sum.inl i => b i
  | Sum.inr _ => 0

@[simp] theorem dualAugA_inl (A : I → Fin n → 𝕜) (i : I) (j : Fin n) :
    dualAugA A (Sum.inl i) j = A i j := rfl

@[simp] theorem dualAugA_inr (A : I → Fin n → 𝕜) (j' j : Fin n) :
    dualAugA A (Sum.inr j') j = if j = j' then 1 else 0 := rfl

@[simp] theorem dualAugB_inl (b : I → 𝕜) (i : I) :
    dualAugB b (Sum.inl i : DualAugRow I n) = b i := rfl

@[simp] theorem dualAugB_inr (b : I → 𝕜) (j' : Fin n) :
    dualAugB b (Sum.inr j' : DualAugRow I n) = 0 := rfl

/-- A viabilidade do sistema aumentado equivale à viabilidade primal (com `x ≥ 0`). -/
theorem isFeasible_dualAug_iff (A : I → Fin n → 𝕜) (b : I → 𝕜) :
    IsFeasible (dualAugA A) (dualAugB b) ↔ PrimalFeasible A b := by
  unfold IsFeasible PrimalFeasible
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, ?_⟩
    · intro i
      have h := hx (Sum.inl i)
      simpa [rowEval] using h
    · intro j'
      have h := hx (Sum.inr j')
      simp only [rowEval, dualAugB_inr, dualAugA_inr, ite_mul, one_mul, zero_mul,
                 Fintype.sum_ite_eq'] at h
      exact h
  · rintro ⟨x, hxA, hxnn⟩
    refine ⟨x, ?_⟩
    intro idx
    rcases idx with i | j'
    · simp only [rowEval, dualAugB_inl, dualAugA_inl]
      exact hxA i
    · simp only [rowEval, dualAugB_inr, dualAugA_inr, ite_mul, one_mul, zero_mul,
                 Fintype.sum_ite_eq']
      exact hxnn j'

/-- **Dualidade forte de PL**: se o primal `min ⟨c,x⟩ s.a. Ax ≥ b, x ≥ 0` é
    viável e limitado inferiormente por `d`, existe `u` dual-viável com
    `⟨u, b⟩ ≥ d`. -/
theorem lp_strong_duality (A : I → Fin n → 𝕜) (b : I → 𝕜) (c : Fin n → 𝕜) (d : 𝕜)
    (hP_feas : PrimalFeasible A b)
    (hP_bound : ∀ x : Fin n → 𝕜,
      (∀ i, b i ≤ ∑ j, A i j * x j) → (∀ j, 0 ≤ x j) → d ≤ ∑ j, c j * x j) :
    ∃ u : I → 𝕜, DualFeasible A c u ∧ d ≤ ∑ i, u i * b i := by
  -- 1. Traduzimos as hipóteses para o sistema aumentado.
  have hAug_feas : IsFeasible (dualAugA A) (dualAugB b) :=
    (isFeasible_dualAug_iff A b).mpr hP_feas
  have hAug_bound : ∀ x : Fin n → 𝕜,
      (∀ idx, dualAugB b idx ≤ ∑ j, dualAugA A idx j * x j) →
      d ≤ ∑ j, c j * x j := by
    intro x hx
    apply hP_bound x
    · intro i
      have h := hx (Sum.inl i)
      simpa using h
    · intro j'
      have h := hx (Sum.inr j')
      simp only [dualAugB_inr, dualAugA_inr, ite_mul, one_mul, zero_mul,
                 Fintype.sum_ite_eq'] at h
      exact h
  -- 2. Aplicamos o Lema de Farkas ao sistema aumentado.
  have hCert := (farkas_lemma (dualAugA A) (dualAugB b) c d hAug_feas).mp hAug_bound
  obtain ⟨u_aug, hu_nn, hu_col, hu_b⟩ := hCert
  -- 3. Decompomos o certificado em u (sobre I) e v (sobre Fin n).
  refine ⟨fun i => u_aug (Sum.inl i), ?_, ?_⟩
  · refine ⟨fun i => hu_nn (Sum.inl i), ?_⟩
    intro j
    have h := hu_col j
    rw [Fintype.sum_sum_type] at h
    simp only [dualAugA_inl, dualAugA_inr, mul_ite, mul_one, mul_zero,
               Fintype.sum_ite_eq] at h
    have hv_nn : 0 ≤ u_aug (Sum.inr j) := hu_nn (Sum.inr j)
    linarith
  · have h : (∑ row, u_aug row * dualAugB b row) = ∑ i, u_aug (Sum.inl i) * b i := by
      rw [Fintype.sum_sum_type]
      simp only [dualAugB_inl, dualAugB_inr, mul_zero, Finset.sum_const_zero, add_zero]
    linarith [hu_b, h.symm ▸ hu_b]

end LeanPlaneconProject
