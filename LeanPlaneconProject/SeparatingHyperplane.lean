import Mathlib.Analysis.LocallyConvex.Separation

open scoped BigOperators

/-! # Teorema do Hiperplano Separador (forma finito-dimensional em ℝⁿ)

    Se `C` é um conjunto convexo fechado de `Fin n → ℝ` e `x₀ ∉ C`, então
    existe um vetor `p` e um escalar `α` tais que o hiperplano
    `{ y | ⟨p, y⟩ = α }` separa estritamente `x₀` de `C`:

      ⟨p, y⟩ ≤ α   para todo y ∈ C,   e   α < ⟨p, x₀⟩.

    A prova **vem da Mathlib**: o teorema geométrico de Hahn–Banach
    `geometric_hahn_banach_closed_point` (em `Analysis.LocallyConvex.Separation`)
    fornece o funcional linear contínuo separador. Aqui apenas o instanciamos
    e convertemos o funcional `f` no vetor `p` pela base canônica
    (`p j = f (Pi.single j 1)`, logo `f y = ∑ j, p j · y j`). -/

namespace LeanPlaneconProject

/-- Um funcional linear contínuo em `Fin n → ℝ` é representado por um vetor
    `p`, com `f y = ∑ j, p j * y j` (base canônica). -/
lemma continuousLinearMap_repr (n : ℕ) (f : (Fin n → ℝ) →L[ℝ] ℝ) (y : Fin n → ℝ) :
    f y = ∑ j : Fin n, f (Pi.single j (1 : ℝ)) * y j := by
  have hdecomp : y = ∑ j : Fin n, Pi.single j (y j) := by
    ext k
    rw [Finset.sum_apply]
    simp only [Pi.single_apply]
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl]
    · intro b _ hbk
      exact if_neg (Ne.symm hbk)
    · intro hk
      simp at hk
  calc
    f y = f (∑ j : Fin n, Pi.single j (y j)) := congrArg f hdecomp
    _ = ∑ j : Fin n, f (Pi.single j (y j)) := by
          rw [map_sum f (fun j => Pi.single j (y j)) Finset.univ]
    _ = ∑ j : Fin n, f (Pi.single j (1 : ℝ)) * y j := by
          apply Finset.sum_congr rfl
          intro j _
          have hs : Pi.single j (y j) = y j • Pi.single j (1 : ℝ) := by
            ext k
            simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          rw [hs, f.map_smul, smul_eq_mul, mul_comm]

/-- **Teorema do Hiperplano Separador** (ℝⁿ): ponto fora de convexo fechado é
    estritamente separado por um hiperplano. -/
theorem separating_hyperplane (n : ℕ) (C : Set (Fin n → ℝ)) (hconv : Convex ℝ C)
    (hclosed : IsClosed C) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∉ C) :
    ∃ p : Fin n → ℝ, ∃ α : ℝ,
      (∀ y ∈ C, ∑ j : Fin n, p j * y j ≤ α) ∧ α < ∑ j : Fin n, p j * x₀ j := by
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point hconv hclosed hx₀
  let p : Fin n → ℝ := fun j => f (Pi.single j (1 : ℝ))
  refine ⟨p, u, ?_, ?_⟩
  · intro y hy
    have hfy : f y = ∑ j : Fin n, p j * y j := by
      dsimp [p]
      exact continuousLinearMap_repr n f y
    exact hfy ▸ (le_of_lt (hf y hy))
  · have hfx₀ : f x₀ = ∑ j : Fin n, p j * x₀ j := by
      dsimp [p]
      exact continuousLinearMap_repr n f x₀
    exact hfx₀.symm ▸ hu

end LeanPlaneconProject
