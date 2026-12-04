import LeanPlaneconProject.StrongDuality

open Finset BigOperators

set_option linter.unusedSectionVars false

/-! # Complementaridade de Folgas (corolário da Dualidade Forte)

    Para o par primal/dual padrão (ver `StrongDuality.lean`), se `x` é
    primal-viável, `u` é dual-viável e os valores-objetivo coincidem
    (`⟨c,x⟩ = ⟨u,b⟩` — o que ocorre no ótimo, pela Dualidade Forte), então
    valem as condições de folgas complementares:

      (A x − b)_i · u_i = 0   para toda linha i,
      (c − uᵀA)_j · x_j = 0   para toda coluna j.

    A prova usa a *identidade do gap*: a folga `⟨c,x⟩ − ⟨u,b⟩` se decompõe
    como soma de termos não-negativos (variável × folga); se essa soma é zero,
    cada termo é zero. -/

namespace LeanPlaneconProject

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

/-- **Dualidade fraca**: para `x` primal-viável e `u` dual-viável,
    `⟨u, b⟩ ≤ ⟨c, x⟩`. -/
theorem lp_weak_duality (A : I → Fin n → 𝕜) (b : I → 𝕜) (c : Fin n → 𝕜)
    {x : Fin n → 𝕜} (hxA : ∀ i, b i ≤ ∑ j, A i j * x j) (hxnn : ∀ j, 0 ≤ x j)
    {u : I → 𝕜} (hu_du : DualFeasible A c u) :
    ∑ i, u i * b i ≤ ∑ j, c j * x j := by
  obtain ⟨hu_nn, hu_le⟩ := hu_du
  calc ∑ i, u i * b i
      ≤ ∑ i, u i * (∑ j, A i j * x j) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (hxA i) (hu_nn i)
    _ = ∑ j, (∑ i, u i * A i j) * x j := by
          have h1 : (∑ i, u i * ∑ j, A i j * x j)
              = ∑ i, ∑ j, u i * (A i j * x j) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
          have h2 : (∑ i, ∑ j, u i * (A i j * x j))
              = ∑ j, ∑ i, u i * (A i j * x j) := Finset.sum_comm
          have h3 : (∑ j, ∑ i, u i * (A i j * x j))
              = ∑ j, (∑ i, u i * A i j) * x j := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            ring
          rw [h1, h2, h3]
    _ ≤ ∑ j, c j * x j := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_right (hu_le j) (hxnn j)

/-- **Identidade do gap**: a folga da dualidade se decompõe como
    `⟨c,x⟩ − ⟨u,b⟩ = Σ_i u_i (A x − b)_i + Σ_j x_j (c − uᵀA)_j`. -/
theorem gap_identity (A : I → Fin n → 𝕜) (b : I → 𝕜) (c : Fin n → 𝕜)
    {x : Fin n → 𝕜} {u : I → 𝕜} :
    (∑ i, u i * (∑ j, A i j * x j - b i)) + (∑ j, x j * (c j - ∑ i, u i * A i j))
      = (∑ j, c j * x j) - (∑ i, u i * b i) := by
  have h1 : (∑ i, u i * (∑ j, A i j * x j - b i))
          = (∑ i, ∑ j, u i * (A i j * x j)) - ∑ i, u i * b i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mul_sub, Finset.mul_sum]
  have h2 : (∑ j, x j * (c j - ∑ i, u i * A i j))
          = (∑ j, c j * x j) - (∑ j, x j * ∑ i, u i * A i j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_sub, mul_comm (x j) (c j)]
  have hcross : (∑ i, ∑ j, u i * (A i j * x j))
              = (∑ j, x j * ∑ i, u i * A i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  rw [h1, h2, hcross]
  ring

/-- **Complementaridade de folgas** (forma de linha): `(A x − b)_i · u_i = 0`. -/
theorem complementary_slackness_row (A : I → Fin n → 𝕜) (b : I → 𝕜) (c : Fin n → 𝕜)
    {x : Fin n → 𝕜} (hxA : ∀ i, b i ≤ ∑ j, A i j * x j) (hxnn : ∀ j, 0 ≤ x j)
    {u : I → 𝕜} (hu_du : DualFeasible A c u)
    (h_match : ∑ j, c j * x j = ∑ i, u i * b i) :
    ∀ i, (∑ j, A i j * x j - b i) * u i = 0 := by
  obtain ⟨hu_nn, hu_le⟩ := hu_du
  have hsum : (∑ i, u i * (∑ j, A i j * x j - b i))
            + (∑ j, x j * (c j - ∑ i, u i * A i j)) = 0 := by
    rw [gap_identity, h_match, sub_self]
  have hterm_row : ∀ i ∈ Finset.univ, 0 ≤ u i * (∑ j, A i j * x j - b i) := by
    intro i _
    exact mul_nonneg (hu_nn i) (by linarith [hxA i])
  have hterm_col : ∀ j ∈ Finset.univ, 0 ≤ x j * (c j - ∑ i, u i * A i j) := by
    intro j _
    exact mul_nonneg (hxnn j) (by linarith [hu_le j])
  have hsum_row_nn : 0 ≤ ∑ i, u i * (∑ j, A i j * x j - b i) :=
    Finset.sum_nonneg hterm_row
  have hsum_col_nn : 0 ≤ ∑ j, x j * (c j - ∑ i, u i * A i j) :=
    Finset.sum_nonneg hterm_col
  have hsum_row_zero : ∑ i, u i * (∑ j, A i j * x j - b i) = 0 := by linarith
  intro i
  have hindiv : u i * (∑ j, A i j * x j - b i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_row).mp hsum_row_zero i (Finset.mem_univ i)
  rw [mul_comm] at hindiv
  exact hindiv

/-- **Complementaridade de folgas** (forma de coluna): `(c − uᵀA)_j · x_j = 0`. -/
theorem complementary_slackness_col (A : I → Fin n → 𝕜) (b : I → 𝕜) (c : Fin n → 𝕜)
    {x : Fin n → 𝕜} (hxA : ∀ i, b i ≤ ∑ j, A i j * x j) (hxnn : ∀ j, 0 ≤ x j)
    {u : I → 𝕜} (hu_du : DualFeasible A c u)
    (h_match : ∑ j, c j * x j = ∑ i, u i * b i) :
    ∀ j, (c j - ∑ i, u i * A i j) * x j = 0 := by
  obtain ⟨hu_nn, hu_le⟩ := hu_du
  have hsum : (∑ i, u i * (∑ j, A i j * x j - b i))
            + (∑ j, x j * (c j - ∑ i, u i * A i j)) = 0 := by
    rw [gap_identity, h_match, sub_self]
  have hterm_row : ∀ i ∈ Finset.univ, 0 ≤ u i * (∑ j, A i j * x j - b i) := by
    intro i _
    exact mul_nonneg (hu_nn i) (by linarith [hxA i])
  have hterm_col : ∀ j ∈ Finset.univ, 0 ≤ x j * (c j - ∑ i, u i * A i j) := by
    intro j _
    exact mul_nonneg (hxnn j) (by linarith [hu_le j])
  have hsum_row_nn : 0 ≤ ∑ i, u i * (∑ j, A i j * x j - b i) :=
    Finset.sum_nonneg hterm_row
  have hsum_col_nn : 0 ≤ ∑ j, x j * (c j - ∑ i, u i * A i j) :=
    Finset.sum_nonneg hterm_col
  have hsum_col_zero : ∑ j, x j * (c j - ∑ i, u i * A i j) = 0 := by linarith
  intro j
  have hindiv : x j * (c j - ∑ i, u i * A i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_col).mp hsum_col_zero j (Finset.mem_univ j)
  rw [mul_comm] at hindiv
  exact hindiv

/-- **Corolário da Dualidade Forte**: se `x` é uma solução primal ótima,
    então existe `u` dual-viável satisfazendo as condições de folgas
    complementares com `x`. -/
theorem complementary_slackness_de_dualidade_forte (A : I → Fin n → 𝕜) (b : I → 𝕜)
    (c : Fin n → 𝕜) {x : Fin n → 𝕜}
    (hxA : ∀ i, b i ≤ ∑ j, A i j * x j) (hxnn : ∀ j, 0 ≤ x j)
    (hx_opt : ∀ y : Fin n → 𝕜,
      (∀ i, b i ≤ ∑ j, A i j * y j) → (∀ j, 0 ≤ y j) →
        ∑ j, c j * x j ≤ ∑ j, c j * y j) :
    ∃ u : I → 𝕜, DualFeasible A c u ∧
      (∀ i, (∑ j, A i j * x j - b i) * u i = 0) ∧
      (∀ j, (c j - ∑ i, u i * A i j) * x j = 0) := by
  have hP_feas : PrimalFeasible A b := ⟨x, hxA, hxnn⟩
  have hP_bound : ∀ y : Fin n → 𝕜,
      (∀ i, b i ≤ ∑ j, A i j * y j) → (∀ j, 0 ≤ y j) →
        (∑ j, c j * x j) ≤ ∑ j, c j * y j := hx_opt
  obtain ⟨u, hu_du, hu_b⟩ := lp_strong_duality A b c (∑ j, c j * x j) hP_feas hP_bound
  have hweak : ∑ i, u i * b i ≤ ∑ j, c j * x j :=
    lp_weak_duality A b c hxA hxnn hu_du
  have h_match : ∑ j, c j * x j = ∑ i, u i * b i := le_antisymm hu_b hweak
  exact ⟨u, hu_du,
    complementary_slackness_row A b c hxA hxnn hu_du h_match,
    complementary_slackness_col A b c hxA hxnn hu_du h_match⟩

end LeanPlaneconProject
