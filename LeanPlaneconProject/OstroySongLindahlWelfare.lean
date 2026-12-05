import LeanPlaneconProject.OstroySongModel

open scoped BigOperators

/-! # Ostroy & Song (2006) — Teorema 1: bem-estar via preços de Lindahl

    Provamos os **teoremas do bem-estar** da Seção 2.1 do artigo, na forma
    **ponderada** (a que a dualidade de PL produz): com pesos `w ≫ 0`, um
    resultado `z` é eficiente se e só se é suportável por **preços de Lindahl
    personalizados**.

    O preço de Lindahl explícito (a solução do dual do LP do planejador) é

      `p_i(a) = w_i · (v_i(a) − v_i·z)`,

    para o qual valem, por construção:

    * (a) cada jogador maximiza `w_i v_i·z − p_i·z` em `z`;
    * (b)+(d) o ofertante tem lucro não-positivo, `∑_i p_i ≤ 0`, e lucro nulo em `z`;
    * (e) sem transferência, `p_i·z = 0`. -/

namespace LeanPlaneconProject

namespace OstroySong

/-- **Equilíbrio de Lindahl ponderado** (por pesos `w`): condições (a), (b)+(d) e (e)
    da Definição 1–2 do artigo, na forma `w_i v_i·z − p_i·z` que emerge da dualidade. -/
def WeightedLindahlEquilibrium {A : Type*} [Fintype A] (v : Fin n → A → ℝ) (w : Fin n → ℝ)
    (z : A → ℝ) (p : Fin n → A → ℝ) : Prop :=
  z ∈ Simplex A ∧
    (∀ i, ∀ z', z' ∈ Simplex A →
      w i * payoff v z' i - dot (p i) z' ≤ w i * payoff v z i - dot (p i) z) ∧
    (∀ a, (∑ i : Fin n, p i a) ≤ 0) ∧
    (∀ i, dot (p i) z = 0)

/-- O vetor indicador do resultado puro `a` (a "cesta" concentrada em `a`). -/
lemma payoff_single {A : Type*} [Fintype A] [DecidableEq A] (v : Fin n → A → ℝ) (a : A) :
    payoff v (Pi.single a (1 : ℝ)) = fun i => v i a := by
  ext i
  simp only [payoff, dot, Pi.single_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [hba]
  · intro ha; simp at ha

lemma single_mem_Simplex {A : Type*} [Fintype A] [DecidableEq A] (a : A) :
    Pi.single a (1 : ℝ) ∈ Simplex A := by
  refine ⟨?_, ?_⟩
  · intro b; by_cases h : b = a <;> simp [Pi.single_apply, h]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro ha; simp at ha

/-- **Segundo Teorema do Bem-Estar** (Seção 2.1): todo maximizador ponderado com
    pesos `w ≫ 0` é um equilíbrio de Lindahl ponderado. -/
theorem second_welfare_theorem {A : Type*} [Fintype A] [DecidableEq A] (v : Fin n → A → ℝ) (w : Fin n → ℝ)
    (z : A → ℝ) (hz : WeightedMax v w z) :
    ∃ p : Fin n → A → ℝ, WeightedLindahlEquilibrium v w z p := by
  classical
  rcases hz with ⟨hz_Z, hz_max⟩
  let p : Fin n → A → ℝ := fun i a => w i * (v i a - payoff v z i)
  have hdot : ∀ i z', z' ∈ Simplex A → dot (p i) z' = w i * (payoff v z' i - payoff v z i) := by
    intro i z' hz'
    calc
      dot (p i) z' = ∑ a : A, (w i * (v i a - payoff v z i)) * z' a := by rfl
      _ = w i * ∑ a : A, (v i a - payoff v z i) * z' a := by
          rw [Finset.mul_sum]
          simp only [mul_assoc]
      _ = w i * (∑ a : A, v i a * z' a - ∑ a : A, payoff v z i * z' a) := by
          congr 1
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro a _
          rw [sub_mul]
      _ = w i * (payoff v z' i - payoff v z i) := by
          congr 1
          rw [show payoff v z' i = ∑ a : A, v i a * z' a from rfl,
            ← Finset.mul_sum, hz'.2, mul_one]
  refine ⟨p, hz_Z, ?_, ?_, ?_⟩
  · intro i z' hz'
    have h := hdot i z' hz'
    rw [h]
    -- w i * payoff v z' i - w i * (payoff v z' i - payoff v z i) = w i * payoff v z i
    have hL : w i * payoff v z' i - w i * (payoff v z' i - payoff v z i) = w i * payoff v z i := by
      ring
    rw [hL]
    -- goal: w i * payoff v z i ≤ w i * payoff v z i - dot (p i) z
    -- hzero: dot (p i) z = 0
    have hz0 : dot (p i) z = 0 := by
      rw [hdot i z hz_Z]
      ring
    rw [hz0, sub_zero]
  · intro a
    dsimp [p]
    have hdistrib : (∑ i : Fin n, w i * (v i a - payoff v z i)) =
        (∑ i : Fin n, w i * v i a) - (∑ i : Fin n, w i * payoff v z i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_sub]
    have hmax : (∑ i : Fin n, w i * v i a) ≤ ∑ i : Fin n, w i * payoff v z i := by
      have hz'_max := hz_max (Pi.single a (1 : ℝ)) (single_mem_Simplex a)
      rw [payoff_single] at hz'_max
      simpa using hz'_max
    rw [hdistrib]
    linarith
  · intro i
    rw [hdot i z hz_Z]
    ring

/-- **Primeiro Teorema do Bem-Estar** (Seção 2.1): todo equilíbrio de Lindahl
    ponderado (com `w ≫ 0`) é eficiente (Pareto-ótimo). -/
theorem first_welfare_theorem {A : Type*} [Fintype A] [DecidableEq A] (v : Fin n → A → ℝ) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (z : A → ℝ) (p : Fin n → A → ℝ)
    (hL : WeightedLindahlEquilibrium v w z p) : Efficient v z := by
  classical
  rcases hL with ⟨hz_Z, hopt, hsupp, hzero⟩
  refine ⟨hz_Z, ?_⟩
  intro z' hz'_Z hdom
  have hsum_le : (∑ i : Fin n, w i * payoff v z' i) ≤ ∑ i : Fin n, w i * payoff v z i := by
    have h1 : ∀ i, w i * payoff v z' i - dot (p i) z' ≤ w i * payoff v z i := by
      intro i
      have h := hopt i z' hz'_Z
      rwa [hzero i, sub_zero] at h
    have hsum1 : (∑ i : Fin n, (w i * payoff v z' i - dot (p i) z')) ≤
        ∑ i : Fin n, w i * payoff v z i :=
      Finset.sum_le_sum (fun i _ => h1 i)
    have hsum_sub : (∑ i : Fin n, (w i * payoff v z' i - dot (p i) z')) =
        (∑ i : Fin n, w i * payoff v z' i) - (∑ i : Fin n, dot (p i) z') := by
      rw [← Finset.sum_sub_distrib]
    have hdot_nonpos : (∑ i : Fin n, dot (p i) z') ≤ 0 := by
      calc
        (∑ i : Fin n, dot (p i) z') = ∑ i : Fin n, ∑ a : A, (p i) a * z' a := by rfl
        _ = ∑ a : A, ∑ i : Fin n, (p i) a * z' a := by rw [Finset.sum_comm]
        _ = ∑ a : A, (∑ i : Fin n, p i a) * z' a := by
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.sum_mul]
        _ ≤ 0 := by
            refine Finset.sum_nonpos (fun a _ => ?_)
            exact mul_nonpos_of_nonpos_of_nonneg (hsupp a) (hz'_Z.1 a)
    have hle : (∑ i : Fin n, w i * payoff v z' i) ≤
        (∑ i : Fin n, w i * payoff v z' i) - (∑ i : Fin n, dot (p i) z') := by
      have hneg : 0 ≤ - (∑ i : Fin n, dot (p i) z') := neg_nonneg.mpr hdot_nonpos
      linarith
    rw [hsum_sub] at hsum1
    exact hle.trans hsum1
  have hsum_ge : (∑ i : Fin n, w i * payoff v z i) ≤ ∑ i : Fin n, w i * payoff v z' i :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hdom i) (hw i).le)
  have hsum_eq : (∑ i : Fin n, w i * payoff v z i) = ∑ i : Fin n, w i * payoff v z' i :=
    le_antisymm hsum_ge hsum_le
  intro i
  have hle : payoff v z i ≤ payoff v z' i := hdom i
  by_contra hne
  have hlt : payoff v z i < payoff v z' i := lt_of_le_of_ne hle hne
  have hsum_lt : (∑ j : Fin n, w j * payoff v z j) < ∑ j : Fin n, w j * payoff v z' j :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hdom j) (hw j).le)
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt (hw i)⟩
  exact (ne_of_lt hsum_lt) hsum_eq

end OstroySong

end LeanPlaneconProject
