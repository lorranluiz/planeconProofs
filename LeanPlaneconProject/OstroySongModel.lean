import LeanPlaneconProject.SeparatingHyperplane
import Mathlib.Analysis.Convex.Topology

open scoped BigOperators
open Filter

/-! # Ostroy & Song (2006) — modelo e caracterização de eficiência

    Formalização do artigo *Correlated Equilibrium and the Pricing of Public
    Goods* (Ostroy & Song, 2006), sobre ℝ.

    Este módulo (Passo 1) define o modelo e prova a caracterização de
    eficiência (a base da Seção 2.1):

    * `efficient_of_weightedMax`: maximizador com pesos estritamente positivos
      é eficiente (Pareto-ótimo).
    * `weightedMax_of_efficient`: todo eficiente é maximizador de uma soma
      ponderada com pesos não-negativos não-nulos (via teorema do hiperplano
      separador). O refinamento "pesos estritamente positivos" (que o artigo
      usa em "eficiente associado a λ≫0") é uma etapa adicional. -/

namespace LeanPlaneconProject

namespace OstroySong

/-- Produto interno entre um vetor de preços e uma distribuição: `p · z`. -/
def dot {A : Type*} [Fintype A] (p z : A → ℝ) : ℝ :=
  ∑ a : A, p a * z a

/-- O **simplexo**: distribuições de probabilidade sobre `A`. -/
def Simplex (A : Type*) [Fintype A] : Set (A → ℝ) := stdSimplex ℝ A

/-- Vetor de utilidades (payoffs) de `z` para cada jogador. -/
def payoff {A : Type*} [Fintype A] (v : Fin n → A → ℝ) (z : A → ℝ) : Fin n → ℝ :=
  fun i => dot (v i) z

/-- **Eficiência (ótimo de Pareto)** — Definição 3. -/
def Efficient {A : Type*} [Fintype A] (v : Fin n → A → ℝ) (z : A → ℝ) : Prop :=
  z ∈ Simplex A ∧
    ∀ z', z' ∈ Simplex A →
      (∀ i, payoff v z i ≤ payoff v z' i) → ∀ i, payoff v z i = payoff v z' i

/-- **Eficiência ponderada** — Definição 4. -/
def WeightedMax {A : Type*} [Fintype A] (v : Fin n → A → ℝ) (w : Fin n → ℝ)
    (z : A → ℝ) : Prop :=
  z ∈ Simplex A ∧
    ∀ z', z' ∈ Simplex A → ∑ i : Fin n, w i * payoff v z' i ≤ ∑ i : Fin n, w i * payoff v z i

/-- Utilidade líquida do jogador `i` após pagar o preço personalizado `p i`. -/
def netUtility {A : Type*} [Fintype A] (v : Fin n → A → ℝ) (p : Fin n → A → ℝ)
    (i : Fin n) (z : A → ℝ) : ℝ :=
  payoff v z i - dot (p i) z

/-- **Equilíbrio de Lindahl** (sem transferência) — Definições 1–2 (condições a–e). -/
def LindahlEquilibrium {A : Type*} [Fintype A] (v : Fin n → A → ℝ) (z : A → ℝ)
    (p : Fin n → A → ℝ) : Prop :=
  z ∈ Simplex A ∧
    (∀ i, ∀ z', z' ∈ Simplex A → netUtility v p i z' ≤ netUtility v p i z) ∧
    (∀ a, 0 ≤ ∑ i : Fin n, p i a) ∧
    (∀ i, dot (p i) z = 0)

/-- Perfil de estratégias: cada um dos `n` jogadores escolhe uma das `m` ações. -/
abbrev Profile (n m : ℕ) := Fin n → Fin m

/-- **Equilíbrio correlacionado** — Definição 5. -/
def CorrelatedEquilibrium {n m : ℕ} (v : Fin n → Profile n m → ℝ)
    (z : Profile n m → ℝ) : Prop :=
  z ∈ Simplex (Profile n m) ∧
    ∀ i, ∀ a_i : Fin m, ∀ d_i : Fin m,
      (∑ p' : Profile n m,
        if p' i = a_i then (v i (Function.update p' i d_i) - v i p') * z p' else 0) ≤ 0

/-- **Eficiência restrita** — Definição 7. -/
def ConstrainedEfficient {n m : ℕ} (v : Fin n → Profile n m → ℝ)
    (z : Profile n m → ℝ) : Prop :=
  CorrelatedEquilibrium v z ∧
    ∀ z', CorrelatedEquilibrium v z' →
      (∀ i, payoff v z i ≤ payoff v z' i) → ∀ i, payoff v z i = payoff v z' i

/-! ### Linearidade do payoff -/

lemma payoff_add {A : Type*} [Fintype A] (v : Fin n → A → ℝ) (z z' : A → ℝ) :
    payoff v (z + z') = payoff v z + payoff v z' := by
  ext i
  simp only [payoff, dot, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  simp only [mul_add]

lemma payoff_smul {A : Type*} [Fintype A] (v : Fin n → A → ℝ) (c : ℝ) (z : A → ℝ) :
    payoff v (c • z) = c • payoff v z := by
  ext i
  simp only [payoff, dot, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ a : A, (v i) a * (c * z a)) = ∑ a : A, c * ((v i) a * z a) := by
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = c * ∑ a : A, (v i) a * z a := by rw [Finset.mul_sum]

/-! ### Caracterização de eficiência -/

/-- **Eficiência ⟸ pesos positivos**. -/
lemma efficient_of_weightedMax {A : Type*} [Fintype A] (v : Fin n → A → ℝ)
    (w : Fin n → ℝ) (hw_pos : ∀ i, 0 < w i) (z : A → ℝ) (hz : WeightedMax v w z) :
    Efficient v z := by
  rcases hz with ⟨hz_Z, hz_max⟩
  refine ⟨hz_Z, ?_⟩
  intro z' hz'_Z hdom
  by_contra hne
  push Not at hne
  rcases hne with ⟨i, hi⟩
  have hlt : payoff v z i < payoff v z' i := lt_of_le_of_ne (hdom i) hi
  have hsum_lt : (∑ j : Fin n, w j * payoff v z j) < ∑ j : Fin n, w j * payoff v z' j :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hdom j) (hw_pos j).le)
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt (hw_pos i)⟩
  exact (not_lt_of_ge (hz_max z' hz'_Z)) hsum_lt

/-- **Eficiência ⟹ pesos não-negativos não-nulos**. Provado pelo teorema do
    hiperplano separador. -/
lemma weightedMax_of_efficient {A : Type*} [Fintype A] (hn : Nonempty (Fin n))
    (v : Fin n → A → ℝ) (z : A → ℝ) (hz : Efficient v z) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧ WeightedMax v w z := by
  classical
  rcases hz with ⟨hz_Z, hz_eff⟩
  let pstar : Fin n → ℝ := payoff v z
  let P : Set (Fin n → ℝ) := payoff v '' Simplex A
  let U : Set (Fin n → ℝ) := { x | ∀ i, pstar i < x i }
  let one : Fin n → ℝ := fun _ => 1
  have hP_convex : Convex ℝ P := by
    rintro x hx y hy a b ha hb hab
    rcases hx with ⟨zx, hzx, rfl⟩
    rcases hy with ⟨zy, hzy, rfl⟩
    refine ⟨a • zx + b • zy, ?_, ?_⟩
    · exact convex_stdSimplex ℝ A hzx hzy ha hb hab
    · calc
        payoff v (a • zx + b • zy) = payoff v (a • zx) + payoff v (b • zy) :=
          payoff_add v (a • zx) (b • zy)
        _ = a • payoff v zx + b • payoff v zy := by rw [payoff_smul, payoff_smul]
  have hU_convex : Convex ℝ U := by
    intro x hx y hy a b ha hb hab i
    have hx' : pstar i < x i := hx i
    have hy' : pstar i < y i := hy i
    have h : pstar i < a * x i + b * y i := by
      by_cases ha' : 0 < a
      · have hx_mul : pstar i * a < x i * a := mul_lt_mul_of_pos_right hx' ha'
        have hy_mul : pstar i * b ≤ y i * b := mul_le_mul_of_nonneg_right hy'.le hb
        have hsum_lt : pstar i * a + pstar i * b < x i * a + y i * b :=
          add_lt_add_of_lt_of_le hx_mul hy_mul
        have hL : pstar i * a + pstar i * b = pstar i := by
          rw [← mul_add, hab, mul_one]
        have hR : x i * a + y i * b = a * x i + b * y i := by ring
        rw [← hL, ← hR]
        exact hsum_lt
      · have ha0 : a = 0 := le_antisymm (le_of_not_gt ha') ha
        have hb1 : b = 1 := by rw [← hab, ha0]; simp
        rw [ha0, hb1]
        simpa using hy'
    simpa [Pi.smul_apply, smul_eq_mul, Pi.add_apply, mul_comm] using h
  have hU_open : IsOpen U := by
    have hU' : U = ⋂ i : Fin n, { x : Fin n → ℝ | pstar i < x i } := by
      ext x; simp [U]
    rw [hU']
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_const : Continuous fun _ : Fin n → ℝ => pstar i) (continuous_apply i)
  have hdisj : Disjoint U P := by
    rw [Set.disjoint_left]
    intro x hxU hxP
    rcases hxP with ⟨z', hz'_Z, hx_eq⟩
    have hdom : ∀ i, payoff v z i ≤ payoff v z' i := by
      intro i
      have hlt : payoff v z i < payoff v z' i := by
        have hxU_i := hxU i
        rw [← hx_eq] at hxU_i
        simpa [pstar] using hxU_i
      exact hlt.le
    have heq : ∀ i, payoff v z i = payoff v z' i := hz_eff z' hz'_Z hdom
    rcases hn with ⟨i0⟩
    have hstrict : payoff v z i0 < payoff v z' i0 := by
      have hxU_i0 := hxU i0
      rw [← hx_eq] at hxU_i0
      simpa [pstar] using hxU_i0
    exact (ne_of_lt hstrict) (heq i0)
  obtain ⟨f, u, hfU, hfP⟩ := geometric_hahn_banach_open hU_convex hU_open hP_convex hdisj
  have hpstarP : pstar ∈ P := ⟨z, hz_Z, rfl⟩
  have hu_le_fpstar : u ≤ f pstar := hfP pstar hpstarP
  have hpstar_closure : pstar ∈ closure U := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (nhds 0) := by
      have ht : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
        Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      exact tendsto_inv_atTop_zero.comp ht
    have hq : Tendsto (fun k : ℕ => pstar + ((k : ℝ) + 1)⁻¹ • one) atTop (nhds pstar) := by
      have hsmul : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ • one) atTop (nhds ((0 : ℝ) • one)) :=
        h1.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ => (one : Fin n → ℝ)) atTop
          (nhds (one : Fin n → ℝ)))
      have hsmul0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹ • one) atTop (nhds (0 : Fin n → ℝ)) := by
        simpa [zero_smul] using hsmul
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (pstar : Fin n → ℝ)) atTop
        (nhds (pstar : Fin n → ℝ))).add hsmul0
    refine mem_closure_of_tendsto hq ?_
    filter_upwards with k
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one, mul_one]
    exact lt_add_of_pos_right _ (inv_pos.mpr (by positivity : 0 < (k : ℝ) + 1))
  have hf_pstar_le_u : f pstar ≤ u := by
    have hf_image : f '' U ⊆ Set.Iio u := by
      rintro y ⟨y', hy', rfl⟩; exact hfU y' hy'
    have hf_closure : closure (f '' U) ⊆ Set.Iic u := by
      rw [← closure_Iio u]
      exact closure_mono hf_image
    have hf_pstar_mem : f pstar ∈ closure (f '' U) :=
      (image_closure_subset_closure_image f.continuous) ⟨pstar, hpstar_closure, rfl⟩
    simpa [Set.mem_Iic] using hf_closure hf_pstar_mem
  have hf_pstar_eq_u : f pstar = u := le_antisymm hf_pstar_le_u hu_le_fpstar
  let l0 : Fin n → ℝ := fun i => f (Pi.single i (1 : ℝ))
  have hrepr : ∀ x : Fin n → ℝ, f x = ∑ i : Fin n, l0 i * x i := by
    intro x
    dsimp [l0]
    exact continuousLinearMap_repr n f x
  have hf_one_neg : f one < 0 := by
    have hmem : pstar + one ∈ U := by
      intro i
      simp only [Pi.add_apply]
      linarith
    have hineq := hfU _ hmem
    have hfexpr : f (pstar + one) = f pstar + f one := by rw [map_add]
    rw [hfexpr, hf_pstar_eq_u] at hineq
    linarith
  have hl0_nonpos : ∀ i, l0 i ≤ 0 := by
    intro i
    by_contra h
    have hpos : 0 < l0 i := lt_of_not_ge h
    obtain ⟨k, hk⟩ := exists_nat_gt ((-f one) / l0 i)
    have hmem : pstar + one + (k : ℝ) • Pi.single i (1 : ℝ) ∈ U := by
      intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hk' : 0 ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
      by_cases hji : j = i
      · simp [Pi.single_apply, hji]
        nlinarith [hk']
      · simp [hji]
        linarith
    have hineq := hfU _ hmem
    have hsingle : f (Pi.single i (1 : ℝ)) = l0 i := by dsimp [l0]
    have hfexpr : f (pstar + one + (k : ℝ) • Pi.single i (1 : ℝ))
        = f pstar + f one + (k : ℝ) * l0 i := by
      rw [map_add, map_add, f.map_smul, smul_eq_mul, hsingle]
    rw [hfexpr, hf_pstar_eq_u] at hineq
    have hlt : f one + (k : ℝ) * l0 i < 0 := by linarith
    have hgt : 0 < f one + (k : ℝ) * l0 i := by
      have hk_lt : (-f one) / l0 i < (k : ℝ) := hk
      rw [div_lt_iff₀ hpos] at hk_lt
      linarith
    exact (not_lt_of_gt hgt) hlt
  have hl0_ne : ∃ i, l0 i < 0 := by
    have hsum_neg : (∑ i : Fin n, l0 i) < 0 := by
      have : f one = ∑ i : Fin n, l0 i := by simpa [one] using hrepr one
      rw [this] at hf_one_neg
      simpa using hf_one_neg
    by_contra h
    push Not at h
    have hsum_zero : (∑ i : Fin n, l0 i) = 0 :=
      Finset.sum_eq_zero (fun i _ => le_antisymm (hl0_nonpos i) (h i))
    exact hsum_neg.ne hsum_zero
  refine ⟨fun i => -l0 i, ?_, ?_, ?_⟩
  · intro i
    exact neg_nonneg.mpr (hl0_nonpos i)
  · rcases hl0_ne with ⟨i, hi⟩
    exact ⟨i, by simpa using hi⟩
  · refine ⟨hz_Z, ?_⟩
    intro z' hz'_Z
    have hpayoffP : payoff v z' ∈ P := ⟨z', hz'_Z, rfl⟩
    have hf_ge : f pstar ≤ f (payoff v z') := by
      rw [hf_pstar_eq_u]
      exact hfP (payoff v z') hpayoffP
    have hl_repr : ∀ x : Fin n → ℝ, (∑ i : Fin n, (-l0 i) * x i) = -f x := by
      intro x
      rw [hrepr x]
      rw [← Finset.sum_neg_distrib]
      simp only [neg_mul]
    calc
      (∑ i : Fin n, (-l0 i) * payoff v z' i) = -f (payoff v z') := hl_repr (payoff v z')
      _ ≤ -f pstar := neg_le_neg hf_ge
      _ = ∑ i : Fin n, (-l0 i) * payoff v z i := (hl_repr (payoff v z)).symm

end OstroySong

end LeanPlaneconProject
