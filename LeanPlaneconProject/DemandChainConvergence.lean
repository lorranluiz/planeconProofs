import LeanPlaneconProject.DemandChain
import Mathlib.Tactic

open scoped BigOperators Matrix
open Filter

/-! # Convergência da cadeia de demandas (Artigo 2, versão sequencial)

    Formaliza a **Parte 2** (convergência `λ̄ → 1 ⟹ ∇L → 0`), na rota de
    sequências com `Tendsto` (sem inventar um algoritmo iterativo — o artigo só
    argumenta por *tâtonnement* verbal).

    Conteúdo:

    * `satisfaction_tendsto_one_iff_slack_tendsto_zero`: para um enlace fixo,
      `λ̄(t) = c/s(t) → 1 ⟺ τ(t) = s(t) − c → 0` (com `c = a_ij·x_j ≠ 0`);
    * `feasible_limit_optimal`: se a produção é justa a cada instante
      (`x(t) = y + S(t)·1`), as sequências convergem e o limite tem satisfação
      plena (`slim = a·xlim`), então o limite é a solução de Leontief
      `xlim = (I−A)⁻¹y`. -/

namespace LeanPlaneconProject

namespace DemandChainConvergence

open Leontief DemandChain

noncomputable section

/-! ## Convergência da satisfação ⟺ convergência da folga -/

/-- Para um enlace fixo com demanda `c ≠ 0`, a satisfação `λ̄(t) = c/s(t)` tende a
    `1` exatamente quando a folga de fornecimento `τ(t) = s(t) − c` tende a `0`. -/
lemma satisfaction_tendsto_one_iff_slack_tendsto_zero (c : ℝ) (s : ℕ → ℝ) (hc : c ≠ 0) :
    Tendsto (fun t : ℕ => c / s t) atTop (nhds 1) ↔
      Tendsto (fun t : ℕ => s t - c) atTop (nhds 0) := by
  constructor
  · intro hs
    have hinv : Tendsto (fun t : ℕ => (c / s t)⁻¹) atTop (nhds (1⁻¹)) := hs.inv₀ one_ne_zero
    have h1 : Tendsto (fun t : ℕ => s t / c) atTop (nhds 1) := by
      simpa [inv_div, inv_one] using hinv
    have h2 : Tendsto (fun t : ℕ => c * (s t / c)) atTop (nhds (c * 1)) :=
      tendsto_const_nhds.mul h1
    have h3 : Tendsto (fun t : ℕ => s t) atTop (nhds c) := by
      simpa [mul_div_cancel₀ _ hc, mul_one] using h2
    simpa using (h3.sub (tendsto_const_nhds (x := c)))
  · intro ht
    have hs : Tendsto (fun t : ℕ => s t) atTop (nhds c) := by
      have h1 : Tendsto (fun t : ℕ => (s t - c) + c) atTop (nhds (0 + c)) :=
        ht.add (tendsto_const_nhds (x := c))
      simpa using h1
    have h2 : Tendsto (fun t : ℕ => c / s t) atTop (nhds (c / c)) :=
      (tendsto_const_nhds (x := c)).div hs hc
    simpa [div_self hc] using h2

/-! ## Limite de pontos viáveis com satisfação plena é ótimo -/

/-- Se a produção é **justa** a cada instante (`x(t) = y + S(t)·1`, sem folga de
    produção), as sequências `x`, `s` convergem, e o limite tem **satisfação
    plena** (`slim = a·xlim`), então o limite é a solução de Leontief
    `xlim = (I−A)⁻¹y`. -/
theorem feasible_limit_optimal {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (x : ℕ → Fin n → ℝ) (s : ℕ → Fin n → Fin n → ℝ) (xlim : Fin n → ℝ) (slim : Fin n → Fin n → ℝ)
    (htight : ∀ t i, x t i = y i + ∑ j : Fin n, s t i j)
    (hx : Tendsto x atTop (nhds xlim)) (hs : Tendsto s atTop (nhds slim))
    (hfull : ∀ i j, slim i j = a i j * xlim j)
    [Invertible (leontiefMatrix a)] :
    ∀ i : Fin n, xlim i = (⅟(leontiefMatrix a) *ᵥ y) i := by
  have hle_all : ∀ i : Fin n, xlim i = y i + ∑ j : Fin n, a i j * xlim j := by
    intro i
    have hxi : Tendsto (fun t : ℕ => x t i) atTop (nhds (xlim i)) :=
      (tendsto_pi_nhds.mp hx) i
    have hsij : ∀ j : Fin n, Tendsto (fun t : ℕ => s t i j) atTop (nhds (slim i j)) := by
      intro j
      exact (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hs) i)) j
    have hsum : Tendsto (fun t : ℕ => ∑ j : Fin n, s t i j) atTop
        (nhds (∑ j : Fin n, slim i j)) := by
      simpa using (tendsto_finsetSum (f := fun j t => s t i j) (a := fun j => slim i j)
        (x := atTop) (s := Finset.univ) (fun j _ => hsij j))
    have hRHS : Tendsto (fun t : ℕ => y i + ∑ j : Fin n, s t i j) atTop
        (nhds (y i + ∑ j : Fin n, slim i j)) := tendsto_const_nhds.add hsum
    have hfunc : (fun t : ℕ => x t i) = fun t => y i + ∑ j : Fin n, s t i j := by
      funext t
      exact htight t i
    have hLHS' : Tendsto (fun t : ℕ => y i + ∑ j : Fin n, s t i j) atTop (nhds (xlim i)) := by
      rw [← hfunc]
      exact hxi
    have hle : xlim i = y i + ∑ j : Fin n, slim i j := tendsto_nhds_unique hLHS' hRHS
    calc
      xlim i = y i + ∑ j : Fin n, slim i j := hle
      _ = y i + ∑ j : Fin n, a i j * xlim j := by
          congr 1
          exact Finset.sum_congr rfl (fun j _ => hfull i j)
  have hIAx : leontiefMatrix a *ᵥ xlim = y := by
    funext i
    have hIA : (leontiefMatrix a *ᵥ xlim) i = xlim i - ∑ j : Fin n, a i j * xlim j := by
      dsimp [leontiefMatrix]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    rw [hIA]
    linarith [hle_all i]
  have hxstar : xlim = ⅟(leontiefMatrix a) *ᵥ y := by
    calc
      xlim = ⅟(leontiefMatrix a) *ᵥ (leontiefMatrix a *ᵥ xlim) := by
          symm
          rw [Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]
      _ = ⅟(leontiefMatrix a) *ᵥ y := by rw [hIAx]
  exact fun i => congrFun hxstar i

end

end DemandChainConvergence

end LeanPlaneconProject
