import LeanPlaneconProject.LeontiefModel
import Mathlib.Tactic

open scoped BigOperators Matrix
open Finset

/-! # Cadeia de Demandas — Lagrangiana e condições KKT (Artigo 2)

    Formaliza o formalismo Lagrangiano da *cadeia de demandas* (Artigo 2,
    arquivos `analise_*.tex`), **na versão corrigida** do modelo: o fornecimento
    deve atender à demanda técnica de cada enlace, isto é, `s_ij ≥ a_ij x_j`.
    (No artigo a restrição aparece com o sinal oposto — "não se fornece mais que
    o demandado" — o que é incompatível com os gradientes G1/G2 que ele próprio
    deduz; adotamos aqui a direção que torna o modelo consistente e equivalente
    ao LP-IO.)

    Conteúdo:

    * `demandSlack`: a folga de **excesso** de fornecimento `τ_ij = s_ij − a_ij x_j`;
    * `satisfaction`: a satisfação `λ̄_ij = a_ij x_j / s_ij` (`λ̄ = 1` ⟺ `s = a·x`);
    * `satisfaction_eq_one_iff_slack_zero`: `λ̄_ij = 1 ⟺ τ_ij = 0`;
    * `DemandChainKKT`: as condições KKT (estacionaridade G1–G2, folga,
      viabilidade dual/primal e complementaridade);
    * `demand_chain_full_satisfaction`: **teorema central** — no ótimo KKT com
      `t > 0` e `a ≥ 0`, não há excesso de fornecimento (`τ_ij = 0`, logo
      `s_ij = a_ij x_j`);
    * `demand_chain_satisfaction_eq_one`: corolário — `λ̄_ij = 1`;
    * `odv_dual_condition`: recuperação da condição dual `λ_i = t_i + ∑ a_ki λ_k`
      (equivalente a `(I−A)ᵀ λ = t`);
    * `production_leontief`: recuperação da condição primal `(I−A)x = y`. -/

namespace LeanPlaneconProject

namespace DemandChain

open Leontief

noncomputable section

/-! ## Grandezas físicas: folga e satisfação -/

/-- **Folga de excesso de fornecimento** do enlace `i → j` (modelo corrigido):
    `τ_ij = s_ij − a_ij x_j ≥ 0`, nula quando `s_ij = a_ij x_j`. -/
def demandSlack {n : ℕ} (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (s : Fin n → Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  s i j - a i j * x j

/-- **Satisfação** do enlace `i → j`: `λ̄_ij = a_ij x_j / s_ij` (a fração da demanda
    técnica atendida; `λ̄_ij = 1` significa fornecimento exato `s_ij = a_ij x_j`). -/
def satisfaction {n : ℕ} (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (s : Fin n → Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  a i j * x j / s i j

/-- A satisfação é plena (`λ̄_ij = 1`) exatamente quando a folga de fornecimento é
    nula (`τ_ij = 0`), desde que haja fornecimento (`s_ij ≠ 0`). -/
lemma satisfaction_eq_one_iff_slack_zero {n : ℕ} (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (s : Fin n → Fin n → ℝ) (i j : Fin n) (h : s i j ≠ 0) :
    satisfaction a x s i j = 1 ↔ demandSlack a x s i j = 0 := by
  dsimp [satisfaction, demandSlack]
  constructor
  · intro hs
    have h1 : s i j = a i j * x j := by
      simpa using (div_eq_iff_mul_eq h).mp hs
    rw [h1]
    exact sub_self (a i j * x j)
  · intro ht
    have h1 : s i j = a i j * x j := sub_eq_zero.mp ht
    have h' : a i j * x j ≠ 0 := by simpa [h1] using h
    rw [h1]
    exact div_self h'

/-! ## A Lagrangiana e as condições KKT -/

/-- A **Lagrangiana da cadeia de demandas** (modelo corrigido): objetivo
    `∑ t_i x_i` menos as restrições de produção (multiplicadores `λ_i`) e as
    restrições bilaterais de fornecimento `s_ij ≥ a_ij x_j` (multiplicadores
    `μ_ij`). Suas derivadas parciais (G1–G2) são as condições de estacionaridade
    de `DemandChainKKT`. -/
def lagrangian {n : ℕ} (t : Fin n → ℝ) (a : Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    (x : Fin n → ℝ) (s : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) (μ : Fin n → Fin n → ℝ)
    (σ : Fin n → ℝ) (τ : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, t i * x i)
    - (∑ i : Fin n, lam i * (x i - y i - ∑ j : Fin n, s i j - σ i))
    - (∑ i : Fin n, ∑ j : Fin n, μ i j * (s i j - a i j * x j - τ i j))

/-- As **condições KKT** do LP bilateral da cadeia de demandas (modelo corrigido):
    * `G1` (`∂L/∂x_i = 0`), `G2` (`∂L/∂s_ij = 0`);
    * folga `τ_ij = s_ij − a_ij x_j`;
    * viabilidade dual `λ, μ ≥ 0` e viabilidade primal `a_ij x_j ≤ s_ij`;
    * complementaridade `λ_i σ_i = 0` e `μ_ij τ_ij = 0`. -/
def DemandChainKKT {n : ℕ} (t : Fin n → ℝ) (a : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (s : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) (μ : Fin n → Fin n → ℝ)
    (σ : Fin n → ℝ) (τ : Fin n → Fin n → ℝ) : Prop :=
  (∀ i : Fin n, t i - lam i + ∑ k : Fin n, μ k i * a k i = 0) ∧
  (∀ i j : Fin n, lam i - μ i j = 0) ∧
  (∀ i j : Fin n, τ i j = s i j - a i j * x j) ∧
  (∀ i : Fin n, 0 ≤ lam i) ∧
  (∀ i j : Fin n, 0 ≤ μ i j) ∧
  (∀ i j : Fin n, a i j * x j ≤ s i j) ∧
  (∀ i : Fin n, lam i * σ i = 0) ∧
  (∀ i j : Fin n, μ i j * τ i j = 0)

/-! ## Teorema central: no ótimo, não há excesso de fornecimento -/

/-- **Teorema central**: num ponto que satisfaz as condições KKT da cadeia de
    demandas, com tempos de trabalho diretos positivos (`t_i > 0`) e coeficientes
    técnicos não-negativos (`a_ij ≥ 0`), **não há excesso de fornecimento** em
    nenhum enlace (`τ_ij = 0`, logo `s_ij = a_ij x_j`). A solução KKT
    não-degenerada tem satisfação plena em todos os enlaces. -/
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

/-- **Corolário**: no ótimo KKT, toda demanda bilateral é plenamente satisfeita
    (`λ̄_ij = 1`), para os enlaces com demanda positiva (`a_ij x_j ≠ 0`). -/
theorem demand_chain_satisfaction_eq_one {n : ℕ} (t : Fin n → ℝ) (a : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (s : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) (μ : Fin n → Fin n → ℝ)
    (σ : Fin n → ℝ) (τ : Fin n → Fin n → ℝ)
    (ht : ∀ i, 0 < t i) (ha : ∀ i j, 0 ≤ a i j)
    (h : DemandChainKKT t a x s lam μ σ τ) (i j : Fin n) (hij : a i j * x j ≠ 0) :
    satisfaction a x s i j = 1 := by
  have hτ0 : τ i j = 0 := demand_chain_full_satisfaction t a x s lam μ σ τ ht ha h i j
  rcases h with ⟨_hG1, _hG2, hτ, _hlamnn, _hμnn, _hs, _hlamσ, _hμτ⟩
  have hs_eq : s i j = a i j * x j := by
    have h' : s i j - a i j * x j = 0 := by
      rw [← hτ i j]
      exact hτ0
    exact sub_eq_zero.mp h'
  dsimp [satisfaction]
  rw [hs_eq]
  exact div_self hij

/-! ## Recuperação das condições primal e dual de Leontief -/

/-- **Condição dual** (de `∂L/∂x_i = 0` e `∂L/∂s_ij = 0`): os ODVs satisfazem
    `λ_i = t_i + ∑_k a_ki λ_k`, isto é, `(I−A)ᵀ λ = t`. -/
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

/-- **Condição primal** (de `∂L/∂λ_i = 0`, satisfação plena e folga de produção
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

/-! ## Equivalência entre a cadeia de demandas e o LP-IO -/

/-- **Viabilidade bilateral** (modelo corrigido): `x` cobre a demanda final e os
    fornecimentos, o fornecimento atende à demanda técnica, e `x, s ≥ 0`. -/
def BilateralFeasible {n : ℕ} (a : Fin n → Fin n → ℝ) (y x : Fin n → ℝ)
    (s : Fin n → Fin n → ℝ) : Prop :=
  (∀ i : Fin n, y i + ∑ j : Fin n, s i j ≤ x i) ∧
  (∀ i j : Fin n, a i j * x j ≤ s i j) ∧
  (∀ i : Fin n, 0 ≤ x i) ∧
  (∀ i j : Fin n, 0 ≤ s i j)

/-- **Viabilidade de Leontief** (LP-IO): `x ≥ y + A x` e `x ≥ 0`. -/
def LeontiefFeasible {n : ℕ} (a : Fin n → Fin n → ℝ) (y x : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, y i + ∑ j : Fin n, a i j * x j ≤ x i) ∧
  (∀ i : Fin n, 0 ≤ x i)

/-- **Equivalência das formulações**: um vetor de produção `x` é viável no LP-IO
    se e somente se existe um fornecimento `s` que o torna viável na formulação
    bilateral da cadeia de demandas (para `a ≥ 0`). -/
theorem bilateral_iff_leontief {n : ℕ} (a : Fin n → Fin n → ℝ) (y x : Fin n → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) :
    (∃ s : Fin n → Fin n → ℝ, BilateralFeasible a y x s) ↔ LeontiefFeasible a y x := by
  constructor
  · rintro ⟨s, ⟨hx, hs, hxnn, _hsnn⟩⟩
    refine ⟨?_, hxnn⟩
    intro i
    have hsum : (∑ j : Fin n, a i j * x j) ≤ ∑ j : Fin n, s i j :=
      Finset.sum_le_sum (fun j _ => hs i j)
    linarith [hx i, hsum]
  · intro h
    rcases h with ⟨hx, hxnn⟩
    refine ⟨fun i j => a i j * x j, ?_, ?_, ?_, ?_⟩
    · intro i
      simpa using hx i
    · intro i j
      change a i j * x j ≤ a i j * x j
      rfl
    · exact hxnn
    · intro i j
      change 0 ≤ a i j * x j
      exact mul_nonneg (ha i j) (hxnn j)

/-! ## Valor ótimo (sob produtividade) -/

/-- Monotonicidade do produto matriz–vetor: para `B ≥ 0` e `u ≤ v` (coordenada a
    coordenada), tem-se `B u ≤ B v`. -/
lemma mulVec_mono_of_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (huv : ∀ i, u i ≤ v i) :
    ∀ i : Fin n, (B *ᵥ u) i ≤ (B *ᵥ v) i := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (huv j) (hB i j))

/-- **Cota inferior do valor ótimo do LP-IO**: para todo `x` viável de Leontief,
    o esforço `tᵀx` é ≥ `tᵀ(I−A)⁻¹y`, sob produtividade `(I−A)⁻¹ ≥ 0` e `t ≥ 0`. -/
theorem leontief_optimal_value_lower_bound {n : ℕ} (t : Fin n → ℝ)
    (a : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) [Invertible (leontiefMatrix a)]
    (ht : ∀ i, 0 ≤ t i) (hinv : ∀ i j, 0 ≤ (⅟(leontiefMatrix a)) i j) :
    ∀ x : Fin n → ℝ, LeontiefFeasible a y x →
      (∑ i : Fin n, t i * (⅟(leontiefMatrix a) *ᵥ y) i) ≤ ∑ i : Fin n, t i * x i := by
  intro x hfeas
  rcases hfeas with ⟨hx, _hxnn⟩
  have hlex : ∀ i, y i ≤ (leontiefMatrix a *ᵥ x) i := by
    intro i
    have hx' : y i ≤ x i - ∑ j : Fin n, a i j * x j := by linarith [hx i]
    have hIAx : (leontiefMatrix a *ᵥ x) i = x i - ∑ j : Fin n, a i j * x j := by
      dsimp [leontiefMatrix]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    rwa [hIAx]
  have hmono : ∀ i, (⅟(leontiefMatrix a) *ᵥ y) i ≤
      (⅟(leontiefMatrix a) *ᵥ (leontiefMatrix a *ᵥ x)) i :=
    mulVec_mono_of_nonneg (⅟(leontiefMatrix a)) y (leontiefMatrix a *ᵥ x) hinv hlex
  have hcancel : (⅟(leontiefMatrix a) *ᵥ (leontiefMatrix a *ᵥ x)) = x := by
    rw [Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]
  have hxle : ∀ i, (⅟(leontiefMatrix a) *ᵥ y) i ≤ x i := by
    intro i
    simpa [hcancel] using hmono i
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hxle i) (ht i))

/-- **Viabilidade da solução de Leontief**: `x* = (I−A)⁻¹y` é viável no LP-IO
    (sob produtividade `(I−A)⁻¹y ≥ 0`). -/
theorem leontief_solution_feasible {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    [Invertible (leontiefMatrix a)]
    (hprod : ∀ i, 0 ≤ (⅟(leontiefMatrix a) *ᵥ y) i) :
    LeontiefFeasible a y (⅟(leontiefMatrix a) *ᵥ y) := by
  let x : Fin n → ℝ := ⅟(leontiefMatrix a) *ᵥ y
  refine ⟨?_, hprod⟩
  intro i
  have hIAx : x i - (a *ᵥ x) i = y i := by
    have h : (leontiefMatrix a *ᵥ x) i = y i := by
      dsimp [x]
      rw [Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]
    have hIA : (leontiefMatrix a *ᵥ x) i = x i - (a *ᵥ x) i := by
      dsimp [leontiefMatrix]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    rw [hIA] at h
    exact h
  change y i + (a *ᵥ x) i ≤ x i
  linarith [hIAx]

end

end DemandChain

end LeanPlaneconProject
