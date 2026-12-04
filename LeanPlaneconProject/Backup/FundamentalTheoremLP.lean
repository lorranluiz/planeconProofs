import LeanPlaneconProject.ComplementarySlackness

open Finset BigOperators EconCSLib.LinearAlgebra

set_option linter.unusedSectionVars false

/-! # Teorema Fundamental da Programação Linear (a partir do Lema de Farkas)

    Para o par primal/dual padrão (min `⟨c,x⟩` s.a. `Ax ≥ b`, `x ≥ 0`), todo
    problema de PL satisfaz **exatamente uma** das três alternativas:

      1. **inviável**;
      2. **viável e ilimitado** inferiormente;
      3. **viável e limitado** inferiormente (⇔ dual viável, com ótimos iguais).

    Cada caso é caracterizado via Farkas:
    * inviabilidade ⇔ certificado de Farkas `u ≥ 0, uᵀA ≤ 0, ⟨u,b⟩ > 0`
      (forma "teorema da alternativa" do Farkas, `theorem_of_alternative`);
    * limitado ⇔ dual viável (via `farkas_lemma`/dualidade forte + dualidade fraca). -/

namespace LeanPlaneconProject

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

/-- O primal é **limitado inferiormente** se existe `d` que limita por baixo o
    objetivo `⟨c,x⟩` de todo ponto viável. -/
def BoundedBelow (A : I → Fin n → 𝕜) (b : I → 𝕜) (c : Fin n → 𝕜) : Prop :=
  ∃ d : 𝕜, ∀ x : Fin n → 𝕜,
    (∀ i, b i ≤ ∑ j, A i j * x j) → (∀ j, 0 ≤ x j) → d ≤ ∑ j, c j * x j

/-- O primal é **ilimitado inferiormente** se não é limitado inferiormente. -/
def UnboundedBelow (A : I → Fin n → 𝕜) (b : I → 𝕜) (c : Fin n → 𝕜) : Prop :=
  ¬ BoundedBelow A b c

/-! ### Inviabilidade ⇔ certificado de Farkas -/

/-- O certificado de Farkas do sistema aumentado (`dualAugA`, `dualAugB`)
    decompõe-se na forma clássica: existe `u ≥ 0` com `uᵀA ≤ 0` e `⟨u,b⟩ > 0`. -/
theorem has_certificate_dualAug_iff (A : I → Fin n → 𝕜) (b : I → 𝕜) :
    HasCertificate (dualAugA A) (dualAugB b) ↔
      ∃ u : I → 𝕜, (∀ i, 0 ≤ u i) ∧ (∀ j, ∑ i, u i * A i j ≤ 0) ∧ (0 < ∑ i, u i * b i) := by
  constructor
  · intro hcert
    obtain ⟨u_aug, hu_nn, hu_zero, hu_pos⟩ := hcert
    refine ⟨fun i => u_aug (Sum.inl i), ?_, ?_, ?_⟩
    · intro i
      exact hu_nn (Sum.inl i)
    · intro j
      have h := hu_zero j
      rw [Fintype.sum_sum_type] at h
      simp only [dualAugA_inl, dualAugA_inr, mul_ite, mul_one, mul_zero,
                 Fintype.sum_ite_eq] at h
      have hv_nn : 0 ≤ u_aug (Sum.inr j) := hu_nn (Sum.inr j)
      linarith
    · have h := hu_pos
      rw [Fintype.sum_sum_type] at h
      simp only [dualAugB_inl, dualAugB_inr, mul_zero, Finset.sum_const_zero, add_zero] at h
      exact h
  · rintro ⟨u, hu_nn, hu_le, hu_pos⟩
    refine ⟨fun row =>
        match row with
        | Sum.inl i => u i
        | Sum.inr j => -∑ i, u i * A i j, ?_, ?_, ?_⟩
    · intro row
      rcases row with i | j
      · exact hu_nn i
      · exact neg_nonneg.mpr (hu_le j)
    · intro j
      rw [Fintype.sum_sum_type]
      simp only [dualAugA_inl, dualAugA_inr, mul_ite, mul_one, mul_zero,
                 Fintype.sum_ite_eq]
      ring
    · rw [Fintype.sum_sum_type]
      simp only [dualAugB_inl, dualAugB_inr, mul_zero, Finset.sum_const_zero, add_zero]
      exact hu_pos

/-- **Inviabilidade via Farkas**: o primal é inviável se e somente se existe
    um certificado de Farkas `u ≥ 0` com `uᵀA ≤ 0` e `⟨u,b⟩ > 0`. -/
theorem primal_infeasible_iff_farkas_certificate (A : I → Fin n → 𝕜) (b : I → 𝕜) :
    ¬ PrimalFeasible A b ↔
      ∃ u : I → 𝕜, (∀ i, 0 ≤ u i) ∧ (∀ j, ∑ i, u i * A i j ≤ 0) ∧ (0 < ∑ i, u i * b i) := by
  rw [← (isFeasible_dualAug_iff A b).not, theorem_of_alternative (dualAugA A) (dualAugB b)]
  exact has_certificate_dualAug_iff A b

/-! ### Limitado ⇔ dual viável -/

/-- O primal (viável) é limitado inferiormente se e somente se o dual é viável.

    `(→)` é a dualidade forte (`lp_strong_duality`, que usa `farkas_lemma`);
    `(←)` é a dualidade fraca. -/
theorem bounded_below_iff_dual_feasible (A : I → Fin n → 𝕜) (b : I → 𝕜) (c : Fin n → 𝕜)
    (hfeas : PrimalFeasible A b) :
    BoundedBelow A b c ↔ ∃ u : I → 𝕜, DualFeasible A c u := by
  constructor
  · intro hbounded
    obtain ⟨d, hd⟩ := hbounded
    obtain ⟨u, hu_du, _⟩ := lp_strong_duality A b c d hfeas hd
    exact ⟨u, hu_du⟩
  · rintro ⟨u, hu_du⟩
    refine ⟨∑ i, u i * b i, ?_⟩
    intro x hxA hxnn
    exact lp_weak_duality A b c hxA hxnn hu_du

/-- O primal (viável) é ilimitado inferiormente se e somente se o dual é inviável. -/
theorem unbounded_below_iff_dual_infeasible (A : I → Fin n → 𝕜) (b : I → 𝕜) (c : Fin n → 𝕜)
    (hfeas : PrimalFeasible A b) :
    UnboundedBelow A b c ↔ ¬ ∃ u : I → 𝕜, DualFeasible A c u := by
  rw [UnboundedBelow]
  exact (bounded_below_iff_dual_feasible A b c hfeas).not

/-! ### Tricotomia -/

/-- **Teorema Fundamental da Programação Linear**: todo PL é exatamente uma de
    (inviável), (viável e ilimitado), (viável e limitado). -/
theorem teorema_fundamental_pl (A : I → Fin n → 𝕜) (b : I → 𝕜) (c : Fin n → 𝕜) :
    (¬ PrimalFeasible A b) ∨
    (PrimalFeasible A b ∧ UnboundedBelow A b c) ∨
    (PrimalFeasible A b ∧ BoundedBelow A b c) := by
  by_cases hfeas : PrimalFeasible A b
  · by_cases hbounded : BoundedBelow A b c
    · exact Or.inr (Or.inr ⟨hfeas, hbounded⟩)
    · exact Or.inr (Or.inl ⟨hfeas, hbounded⟩)
  · exact Or.inl hfeas

end LeanPlaneconProject
