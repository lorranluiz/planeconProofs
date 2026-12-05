import LeanPlaneconProject.LeontiefModel
import Mathlib.Tactic

open scoped BigOperators Matrix
open Finset

/-! # Cadeia de Demandas — Lagrangiana e condições KKT (Artigo 2)

    Formaliza o formalismo Lagrangiano da *cadeia de demandas* (Artigo 2,
    arquivos `analise_*.tex`): o LP bilateral com restrições por enlace, as
    condições KKT e o teorema central de que a satisfação plena (`lam̄ = 1`)
    caracteriza o ótimo.

    Conteúdo:

    * `demandSlack`: a folga da demanda `τ_ij = a_ij x_j − s_ij`;
    * `satisfaction`: a satisfação física `lam̄_ij = s_ij/(a_ij x_j)`;
    * `satisfaction_eq_one_iff_slack_zero`: `lam̄_ij = 1 ⟺ τ_ij = 0`;
    * `DemandChainKKT`: as condições KKT (estacionaridade G1–G2, folga,
      viabilidade dual/primal e complementaridade);
    * `demand_chain_full_satisfaction`: **teorema central** — no ótimo KKT com
      `t > 0` e `a ≥ 0`, toda folga de demanda é nula (`τ_ij = 0`);
    * `demand_chain_satisfaction_eq_one`: corolário — `lam̄_ij = 1`;
    * `odv_dual_condition`: recuperação da condição dual `lam_i = t_i + ∑ a_ki lam_k`
      (equivalente a `(I−A)ᵀ lam = t`);
    * `production_leontief`: recuperação da condição primal `(I−A)x = y`.

    A "cadeia de demandas" é a máquina de estados da Seção III do artigo HTML; a
    Lagrangiana aqui demonstra, por KKT, que ela atinge o ótimo do sistema de
    Leontief exatamente quando toda demanda bilateral é satisfeita. -/

namespace LeanPlaneconProject

namespace DemandChain

noncomputable section

/-! ## Grandezas físicas: folga e satisfação -/

/-- **Folga da demanda** do enlace `i → j`: `τ_ij = a_ij x_j − s_ij`. -/
def demandSlack {n : ℕ} (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (s : Fin n → Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  a i j * x j - s i j

/-- **Satisfação** do enlace `i → j`: `lam̄_ij = s_ij / (a_ij x_j)`. -/
def satisfaction {n : ℕ} (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (s : Fin n → Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  s i j / (a i j * x j)

/-- A satisfação é plena (`lam̄_ij = 1`) exatamente quando a folga da demanda é nula
    (`τ_ij = 0`), desde que haja demanda positiva (`a_ij x_j ≠ 0`). -/
lemma satisfaction_eq_one_iff_slack_zero {n : ℕ} (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (s : Fin n → Fin n → ℝ) (i j : Fin n) (h : a i j * x j ≠ 0) :
    satisfaction a x s i j = 1 ↔ demandSlack a x s i j = 0 := by
  dsimp [satisfaction, demandSlack]
  constructor
  · intro hs
    have h1 : s i j = a i j * x j := by
      simpa using ((div_eq_iff_mul_eq h).mp hs).symm
    rw [h1]
    ring
  · intro ht
    have h1 : s i j = a i j * x j := (sub_eq_zero.mp ht).symm
    rw [h1]
    exact div_self h

/-! ## A Lagrangiana e as condições KKT -/

/-- A **Lagrangiana da cadeia de demandas**: objetivo `∑ t_i x_i` menos as
    restrições de produção (multiplicadores `lam_i`) e as restrições bilaterais de
    demanda (multiplicadores `μ_ij`). Suas derivadas parciais (G1–G4) são as
    condições de estacionaridade de `DemandChainKKT`. -/
def lagrangian {n : ℕ} (t : Fin n → ℝ) (a : Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    (x : Fin n → ℝ) (s : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) (μ : Fin n → Fin n → ℝ)
    (σ : Fin n → ℝ) (τ : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, t i * x i)
    - (∑ i : Fin n, lam i * (x i - y i - ∑ j : Fin n, s i j - σ i))
    - (∑ i : Fin n, ∑ j : Fin n, μ i j * (a i j * x j - s i j - τ i j))

/-- As **condições KKT** do LP bilateral da cadeia de demandas:
    * `G1` (`∂L/∂x_i = 0`), `G2` (`∂L/∂s_ij = 0`);
    * folga `τ_ij = a_ij x_j − s_ij`;
    * viabilidade dual `lam, μ ≥ 0` e viabilidade primal `s_ij ≤ a_ij x_j`;
    * complementaridade `lam_i σ_i = 0` e `μ_ij τ_ij = 0`. -/
def DemandChainKKT {n : ℕ} (t : Fin n → ℝ) (a : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (s : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) (μ : Fin n → Fin n → ℝ)
    (σ : Fin n → ℝ) (τ : Fin n → Fin n → ℝ) : Prop :=
  (∀ i : Fin n, t i - lam i + ∑ k : Fin n, μ k i * a k i = 0) ∧
  (∀ i j : Fin n, lam i - μ i j = 0) ∧
  (∀ i j : Fin n, τ i j = a i j * x j - s i j) ∧
  (∀ i : Fin n, 0 ≤ lam i) ∧
  (∀ i j : Fin n, 0 ≤ μ i j) ∧
  (∀ i j : Fin n, s i j ≤ a i j * x j) ∧
  (∀ i : Fin n, lam i * σ i = 0) ∧
  (∀ i j : Fin n, μ i j * τ i j = 0)

/-! ## Teorema central: no ótimo, toda demanda é satisfeita -/

/-- **Teorema central**: num ponto que satisfaz as condições KKT da cadeia de
    demandas, com tempos de trabalho diretos positivos (`t_i > 0`) e coeficientes
    técnicos não-negativos (`a_ij ≥ 0`), **toda** folga de demanda é nula
    (`τ_ij = 0`). Em particular, a solução KKT não-degenerada tem satisfação
    plena em todos os enlaces. -/
theorem demand_chain_full_satisfaction {n : ℕ} (t : Fin n → ℝ) (a : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (s : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) (μ : Fin n → Fin n → ℝ)
    (σ : Fin n → ℝ) (τ : Fin n → Fin n → ℝ)
    (ht : ∀ i, 0 < t i) (ha : ∀ i j, 0 ≤ a i j)
    (h : DemandChainKKT t a x s lam μ σ τ) :
    ∀ i j : Fin n, τ i j = 0 := by
  rcases h with ⟨hG1, hG2, hτ, _hlamnn, hμnn, hs, _hlamσ, hμτ⟩
  intro i j
  by_contra hne
  have hτ_nn : 0 ≤ τ i j := by
    rw [hτ i j]
    exact sub_nonneg.mpr (hs i j)
  have hτ_pos : 0 < τ i j := lt_of_le_of_ne hτ_nn (ne_comm.mp hne)
  have hμij : μ i j = 0 := by
    have h0 : μ i j = 0 ∨ τ i j = 0 := mul_eq_zero.mp (hμτ i j)
    exact h0.resolve_right (ne_of_gt hτ_pos)
  have hlami : lam i = 0 := by
    have h' := hG2 i j
    rw [hμij] at h'
    simpa using h'
  have hlami_eq : lam i = t i + ∑ k : Fin n, μ k i * a k i := by
    linarith [hG1 i]
  have hsum_nn : 0 ≤ ∑ k : Fin n, μ k i * a k i :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hμnn k i) (ha k i))
  have hlami_pos : 0 < lam i := by
    rw [hlami_eq]
    linarith [ht i, hsum_nn]
  exact (ne_of_gt hlami_pos) hlami

/-- **Corolário**: no ótimo KKT, toda demanda bilateral tem satisfação plena
    (`lam̄_ij = 1`), para os enlaces com demanda positiva. -/
theorem demand_chain_satisfaction_eq_one {n : ℕ} (t : Fin n → ℝ) (a : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (s : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) (μ : Fin n → Fin n → ℝ)
    (σ : Fin n → ℝ) (τ : Fin n → Fin n → ℝ)
    (ht : ∀ i, 0 < t i) (ha : ∀ i j, 0 ≤ a i j)
    (h : DemandChainKKT t a x s lam μ σ τ) (i j : Fin n) (hij : a i j * x j ≠ 0) :
    satisfaction a x s i j = 1 := by
  have hτ0 : τ i j = 0 := demand_chain_full_satisfaction t a x s lam μ σ τ ht ha h i j
  rcases h with ⟨_hG1, _hG2, hτ, _hlamnn, _hμnn, _hs, _hlamσ, _hμτ⟩
  have hslack : demandSlack a x s i j = 0 := by
    dsimp [demandSlack]
    rw [hτ i j] at hτ0
    exact hτ0
  exact (satisfaction_eq_one_iff_slack_zero a x s i j hij).mpr hslack

/-! ## Recuperação das condições primal e dual de Leontief -/

/-- **Condição dual** (de `∂L/∂x_i = 0` e `∂L/∂s_ij = 0`): os ODVs satisfazem
    `lam_i = t_i + ∑_k a_ki lam_k`, isto é, `(I−A)ᵀ lam = t`. -/
lemma odv_dual_condition {n : ℕ} (t : Fin n → ℝ) (a : Fin n → Fin n → ℝ)
    (lam : Fin n → ℝ) (μ : Fin n → Fin n → ℝ)
    (hG1 : ∀ i, t i - lam i + ∑ k : Fin n, μ k i * a k i = 0)
    (hG2 : ∀ i j, lam i - μ i j = 0) :
    ∀ i : Fin n, lam i = t i + ∑ k : Fin n, lam k * a k i := by
  intro i
  have h1 : lam i = t i + ∑ k : Fin n, μ k i * a k i := by linarith [hG1 i]
  calc
    lam i = t i + ∑ k : Fin n, μ k i * a k i := h1
    _ = t i + ∑ k : Fin n, lam k * a k i := by
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        have hk : μ k i = lam k := by linarith [hG2 k i]
        rw [hk]

/-- **Condição primal** (de `∂L/∂lam_i = 0`, satisfação plena e folga de produção
    nula): a produção satisfaz `x_i = y_i + ∑_j a_ij x_j`, isto é, `(I−A)x = y`. -/
lemma production_leontief {n : ℕ} (a : Fin n → Fin n → ℝ) (y x : Fin n → ℝ)
    (s : Fin n → Fin n → ℝ) (σ : Fin n → ℝ)
    (hG3 : ∀ i, x i - y i - ∑ j : Fin n, s i j - σ i = 0)
    (hσ : ∀ i, σ i = 0)
    (hτ0 : ∀ i j, s i j = a i j * x j) :
    ∀ i : Fin n, x i = y i + ∑ j : Fin n, a i j * x j := by
  intro i
  have hsum : (∑ j : Fin n, s i j) = ∑ j : Fin n, a i j * x j :=
    Finset.sum_congr rfl (fun j _ => hτ0 i j)
  calc
    x i = y i + (∑ j : Fin n, s i j) + σ i := by linarith [hG3 i]
    _ = y i + (∑ j : Fin n, a i j * x j) + σ i := by rw [hsum]
    _ = y i + (∑ j : Fin n, a i j * x j) := by rw [hσ i]; ring

end

end DemandChain

end LeanPlaneconProject
