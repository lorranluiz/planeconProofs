import LeanPlaneconProject.OstroySongLindahlCEWelfare
import LeanPlaneconProject.ComplementarySlackness
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
open Finset

/-! # Ostroy & Song (2006) — dualidade PL com restrições de incentivo

    Formaliza a Seção 2.3.1: o programa linear do planejador com as restrições
    de compatibilidade de incentivos (equilíbrio correlacionado) e a dualidade
    que dele resulta. Provamos:

    * `lindahlPrice_dot_zero` (**Lema 2**): os preços de Lindahl explícitos
      `p_i(a) = w_i (v_i(a) - v_i·z)` satisfazem `p_i·z = 0`.
    * `ic_complementary_slackness` (**Lema 3**, parte "no ótimo"): se `z`
      maximiza a soma ponderada restrita aos equilíbrios correlacionados, a
      folga complementar das restrições IC é nula: existe `α ≥ 0` com
      `α_i(d_i | a_i) · icConstraint = 0`.

    Como a maquinaria de dualidade forte disponível (`StrongDuality` /
    `ComplementarySlackness`, baseada no `farkas_lemma` da EconCSLib) usa
    colunas indexadas por `Fin k`, representamos as variáveis do LP por
    `Fin (m^n)` (via `finFunctionFinEquiv`) e transportamos os resultados de
    volta para `Profile n m`. -/

namespace LeanPlaneconProject

namespace OstroySong

noncomputable section

/-! ### Lema 2: os preços do dual têm `p_i · z = 0` -/

/-- O preço de Lindahl explícito do jogador `i`, solução do dual (sem/com
    restrições de incentivo): `p_i(a) = w_i (v_i(a) - v_i·z)`. -/
def lindahlPrice {A : Type*} [Fintype A] (v : Fin n → A → ℝ) (w : Fin n → ℝ)
    (z : A → ℝ) : Fin n → A → ℝ :=
  fun i a => w i * (v i a - payoff v z i)

/-- **Lema 2**: para `z ∈ Simplex`, o preço de Lindahl satisfaz `p_i · z = 0`
    (a condição de lucro nulo / sem transferência do equilíbrio de Lindahl). -/
lemma lindahlPrice_dot_zero {A : Type*} [Fintype A] (v : Fin n → A → ℝ) (w : Fin n → ℝ)
    (z : A → ℝ) (hz : z ∈ Simplex A) (i : Fin n) :
    dot (lindahlPrice v w z i) z = 0 := by
  classical
  have hdot : dot (lindahlPrice v w z i) z = w i * (payoff v z i - payoff v z i) := by
    calc
      dot (lindahlPrice v w z i) z = ∑ a : A, (w i * (v i a - payoff v z i)) * z a := rfl
      _ = w i * ∑ a : A, (v i a - payoff v z i) * z a := by
          rw [Finset.mul_sum]
          simp only [mul_assoc]
      _ = w i * (∑ a : A, v i a * z a - ∑ a : A, payoff v z i * z a) := by
          congr 1
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro a _
          rw [sub_mul]
      _ = w i * (payoff v z i - payoff v z i) := by
          congr 1
          rw [show payoff v z i = ∑ a : A, v i a * z a from rfl,
            ← Finset.mul_sum, hz.2, mul_one]
  rw [hdot, sub_self, mul_zero]

/-! ### O LP do planejador com restrições de incentivo -/

/-- Índice das linhas do LP com IC: uma linha IC `(i, a_i, d_i)` por
    desvio `a_i → d_i` do jogador `i`, e duas linhas que impõem `∑ z = 1`
    (desigualdades `∑ z ≥ 1` e `-∑ z ≥ -1`). -/
abbrev ICRow (n m : ℕ) := (Fin n × Fin m × Fin m) ⊕ Unit ⊕ Unit

/-- Equivalência entre perfis `Fin n → Fin m` e `Fin (m^n)`. -/
def profEquiv (n m : ℕ) : Profile n m ≃ Fin (m ^ n) :=
  finFunctionFinEquiv (m := m) (n := n)

/-- `z` reindexado como função sobre `Fin (m^n)`. -/
def zOnFin {n m : ℕ} (z : Profile n m → ℝ) : Fin (m ^ n) → ℝ :=
  fun p => z ((profEquiv n m).symm p)

/-- A matriz `A` do LP: linha IC = `-icConstraint` (para `-icConstraint ≥ 0`
    significar `icConstraint ≤ 0`), linhas do simplex = `∑ z ≥ 1` e `-∑ z ≥ -1`. -/
def icRowA {n m : ℕ} (v : Fin n → Profile n m → ℝ) (r : ICRow n m) (p : Fin (m ^ n)) : ℝ :=
  match r with
  | Sum.inl (i, a_i, d_i) =>
      -(if ((profEquiv n m).symm p) i = a_i
        then v i (Function.update ((profEquiv n m).symm p) i d_i) - v i ((profEquiv n m).symm p)
        else 0)
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => -1

/-- O vetor `b` do LP. -/
def icRowB {n m : ℕ} : ICRow n m → ℝ := fun r =>
  match r with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => -1

/-- O objetivo do LP (minimizar): `-∑_i w_i v_i(p)`, cujo mínimo equivale a
    maximizar a soma ponderada dos payoffs. -/
def icObj {n m : ℕ} (v : Fin n → Profile n m → ℝ) (w : Fin n → ℝ) : Fin (m ^ n) → ℝ :=
  fun p => -∑ i : Fin n, w i * v i ((profEquiv n m).symm p)

/-! ### Lemas auxiliares: transporte entre `Profile n m` e `Fin (m^n)` -/

/-- Soma de `zOnFin` coincide com a soma original sobre os perfis. -/
lemma sum_zOnFin {n m : ℕ} (z : Profile n m → ℝ) :
    ∑ p : Fin (m ^ n), zOnFin z p = ∑ a : Profile n m, z a := by
  dsimp [zOnFin]
  exact Equiv.sum_comp (profEquiv n m).symm z

@[simp] lemma icRowB_ic {n m : ℕ} (i : Fin n) (a_i d_i : Fin m) :
    icRowB (Sum.inl (i, a_i, d_i) : ICRow n m) = (0 : ℝ) := rfl

@[simp] lemma icRowB_simplexPos {n m : ℕ} :
    icRowB (Sum.inr (Sum.inl () : Unit ⊕ Unit) : ICRow n m) = (1 : ℝ) := rfl

@[simp] lemma icRowB_simplexNeg {n m : ℕ} :
    icRowB (Sum.inr (Sum.inr () : Unit ⊕ Unit) : ICRow n m) = (-1 : ℝ) := rfl

/-- A soma de uma linha IC do LP é o negativo da restrição IC correspondente. -/
lemma icRowA_sum_eq_neg {n m : ℕ} (v : Fin n → Profile n m → ℝ) (z : Profile n m → ℝ)
    (i : Fin n) (a_i d_i : Fin m) :
    ∑ p : Fin (m ^ n), icRowA v (Sum.inl (i, a_i, d_i)) p * zOnFin z p
      = - icConstraint v i a_i d_i z := by
  classical
  calc
    ∑ p : Fin (m ^ n), icRowA v (Sum.inl (i, a_i, d_i)) p * zOnFin z p
      = ∑ a : Profile n m, icRowA v (Sum.inl (i, a_i, d_i)) ((profEquiv n m) a) * z a := by
          have h := Equiv.sum_comp (profEquiv n m)
            (fun p : Fin (m ^ n) => icRowA v (Sum.inl (i, a_i, d_i)) p * zOnFin z p)
          simpa [zOnFin] using h.symm
      _ = ∑ a : Profile n m,
            -(if a i = a_i then v i (Function.update a i d_i) - v i a else 0) * z a := by
          apply Finset.sum_congr rfl
          intro a _
          simp [icRowA]
      _ = -∑ a : Profile n m, (if a i = a_i then v i (Function.update a i d_i) - v i a else 0) * z a := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ = -∑ a : Profile n m,
            (if a i = a_i then (v i (Function.update a i d_i) - v i a) * z a else 0) := by
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          by_cases h : a i = a_i <;> simp [h]
      _ = - icConstraint v i a_i d_i z := rfl

/-- A soma da linha `∑ z ≥ 1` do LP é a soma original sobre os perfis. -/
lemma icRowA_simplexPos_sum {n m : ℕ} (v : Fin n → Profile n m → ℝ) (z : Profile n m → ℝ) :
    ∑ p : Fin (m ^ n), icRowA v (Sum.inr (Sum.inl () : Unit ⊕ Unit)) p * zOnFin z p
      = ∑ a : Profile n m, z a := by
  calc
    ∑ p : Fin (m ^ n), icRowA v (Sum.inr (Sum.inl () : Unit ⊕ Unit)) p * zOnFin z p
      = ∑ p : Fin (m ^ n), zOnFin z p := by
          apply Finset.sum_congr rfl
          intro p _
          simp [icRowA]
      _ = ∑ a : Profile n m, z a := sum_zOnFin z

/-- A soma da linha `-∑ z ≥ -1` do LP é o negativo da soma original. -/
lemma icRowA_simplexNeg_sum {n m : ℕ} (v : Fin n → Profile n m → ℝ) (z : Profile n m → ℝ) :
    ∑ p : Fin (m ^ n), icRowA v (Sum.inr (Sum.inr () : Unit ⊕ Unit)) p * zOnFin z p
      = -∑ a : Profile n m, z a := by
  calc
    ∑ p : Fin (m ^ n), icRowA v (Sum.inr (Sum.inr () : Unit ⊕ Unit)) p * zOnFin z p
      = ∑ p : Fin (m ^ n), (-1 : ℝ) * zOnFin z p := by
          apply Finset.sum_congr rfl
          intro p _
          simp [icRowA]
      _ = -∑ p : Fin (m ^ n), zOnFin z p := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro p _
          ring
      _ = -∑ a : Profile n m, z a := by rw [sum_zOnFin z]

/-- A soma do objetivo do LP é o negativo da soma ponderada dos payoffs. -/
lemma icObj_sum_eq_neg_weighted {n m : ℕ} (v : Fin n → Profile n m → ℝ) (w : Fin n → ℝ)
    (z : Profile n m → ℝ) :
    ∑ p : Fin (m ^ n), icObj v w p * zOnFin z p = -∑ i : Fin n, w i * payoff v z i := by
  classical
  calc
    ∑ p : Fin (m ^ n), icObj v w p * zOnFin z p
      = ∑ a : Profile n m, icObj v w ((profEquiv n m) a) * z a := by
          have h := Equiv.sum_comp (profEquiv n m)
            (fun p : Fin (m ^ n) => icObj v w p * zOnFin z p)
          simpa [zOnFin] using h.symm
      _ = ∑ a : Profile n m, (-∑ i : Fin n, w i * v i a) * z a := by
          apply Finset.sum_congr rfl
          intro a _
          simp [icObj]
      _ = -∑ i : Fin n, w i * payoff v z i := by
          have h : ∑ a : Profile n m, (-∑ i : Fin n, w i * v i a) * z a
              = -∑ i : Fin n, w i * payoff v z i := by
            calc
              ∑ a : Profile n m, (-∑ i : Fin n, w i * v i a) * z a
                = -∑ a : Profile n m, (∑ i : Fin n, w i * v i a) * z a := by
                    rw [← Finset.sum_neg_distrib]
                    apply Finset.sum_congr rfl
                    intro a _
                    ring
              _ = -∑ a : Profile n m, ∑ i : Fin n, (w i * v i a) * z a := by
                    congr 1
                    apply Finset.sum_congr rfl
                    intro a _
                    rw [Finset.sum_mul]
              _ = -∑ i : Fin n, ∑ a : Profile n m, (w i * v i a) * z a := by
                    congr 1
                    rw [Finset.sum_comm]
              _ = -∑ i : Fin n, w i * ∑ a : Profile n m, v i a * z a := by
                    congr 1
                    apply Finset.sum_congr rfl
                    intro i _
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro a _
                    ring
              _ = -∑ i : Fin n, w i * payoff v z i := rfl
          exact h

/-- Viabilidade do LP com IC equivale a ser um equilíbrio correlacionado. -/
lemma zFin_feasible_iff_ce {n m : ℕ} (v : Fin n → Profile n m → ℝ) (z : Profile n m → ℝ) :
    (∀ r : ICRow n m, icRowB r ≤ ∑ p : Fin (m ^ n), icRowA v r p * zOnFin z p) ∧
      (∀ p : Fin (m ^ n), 0 ≤ zOnFin z p) ↔ CorrelatedEquilibrium v z := by
  classical
  constructor
  · rintro ⟨hfeas, hnn⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro a
      have h := hnn ((profEquiv n m) a)
      simpa [zOnFin] using h
    · have hplus := hfeas (Sum.inr (Sum.inl () : Unit ⊕ Unit) : ICRow n m)
      have hminus := hfeas (Sum.inr (Sum.inr () : Unit ⊕ Unit) : ICRow n m)
      have hsum_pos : (1 : ℝ) ≤ ∑ a : Profile n m, z a := by
        rw [icRowA_simplexPos_sum v z] at hplus
        simpa [icRowB] using hplus
      have hsum_neg : (∑ a : Profile n m, z a) ≤ (1 : ℝ) := by
        rw [icRowA_simplexNeg_sum v z] at hminus
        have hminus' : (-1 : ℝ) ≤ -∑ a : Profile n m, z a := by simpa [icRowB] using hminus
        linarith
      exact le_antisymm hsum_neg hsum_pos
    · intro i a_i d_i
      have hic := hfeas (Sum.inl (i, a_i, d_i) : ICRow n m)
      rw [icRowB_ic, icRowA_sum_eq_neg v z i a_i d_i] at hic
      exact neg_nonneg.mp hic
  · intro hz_ce
    rcases hz_ce with ⟨hz_simp, hz_ic⟩
    constructor
    · intro r
      rcases r with ⟨i, a_i, d_i⟩ | s
      · rw [icRowB_ic, icRowA_sum_eq_neg v z i a_i d_i]
        exact neg_nonneg.mpr (hz_ic i a_i d_i)
      · rcases s with _ | _
        · have hsum : (∑ a : Profile n m, z a) = (1 : ℝ) := hz_simp.2
          rw [icRowA_simplexPos_sum v z]
          simp [icRowB, hsum]
        · have hsum : (∑ a : Profile n m, z a) = (1 : ℝ) := hz_simp.2
          rw [icRowA_simplexNeg_sum v z]
          simp [icRowB, hsum]
    · intro p
      exact hz_simp.1 ((profEquiv n m).symm p)

/-! ### Lema 3 no ótimo: folga complementar das restrições IC -/

/-- **Lema 3 (folga complementar, no ótimo)**: se `z` maximiza a soma ponderada
    restrita aos equilíbrios correlacionados, existe `α ≥ 0` tal que
    `α_i(d_i | a_i) · icConstraint v i a_i d_i z = 0` para todo desvio. -/
theorem ic_complementary_slackness {n m : ℕ} (v : Fin n → Profile n m → ℝ) (w : Fin n → ℝ)
    (z : Profile n m → ℝ)
    (hz_ce : CorrelatedEquilibrium v z)
    (hz_opt : ∀ y : Profile n m → ℝ, CorrelatedEquilibrium v y →
        ∑ i : Fin n, w i * payoff v y i ≤ ∑ i : Fin n, w i * payoff v z i) :
    ∃ α : Fin n → Fin m → Fin m → ℝ,
      (∀ i a_i d_i, 0 ≤ α i a_i d_i) ∧
      (∀ i a_i d_i, α i a_i d_i * icConstraint v i a_i d_i z = 0) := by
  classical
  have hxA : ∀ r : ICRow n m, icRowB r ≤ ∑ p : Fin (m ^ n), icRowA v r p * zOnFin z p :=
    (zFin_feasible_iff_ce v z).mpr hz_ce |>.1
  have hxnn : ∀ p : Fin (m ^ n), 0 ≤ zOnFin z p := by
    intro p
    exact hz_ce.1.1 ((profEquiv n m).symm p)
  have hx_opt : ∀ yFin : Fin (m ^ n) → ℝ,
      (∀ r : ICRow n m, icRowB r ≤ ∑ p : Fin (m ^ n), icRowA v r p * yFin p) →
      (∀ p : Fin (m ^ n), 0 ≤ yFin p) →
      ∑ p : Fin (m ^ n), icObj v w p * zOnFin z p ≤ ∑ p : Fin (m ^ n), icObj v w p * yFin p := by
    intro yFin hfeas_y hy_nn
    let y : Profile n m → ℝ := fun a => yFin ((profEquiv n m) a)
    have hy_ce : CorrelatedEquilibrium v y := by
      have hzOnFin_eq : zOnFin y = yFin := by
        funext p
        simp [zOnFin, y]
      have hfeas' : ∀ r : ICRow n m, icRowB r ≤ ∑ p : Fin (m ^ n), icRowA v r p * (zOnFin y) p := by
        intro r
        rw [hzOnFin_eq]
        exact hfeas_y r
      have hnn' : ∀ p : Fin (m ^ n), 0 ≤ (zOnFin y) p := by
        intro p
        rw [hzOnFin_eq]
        exact hy_nn p
      exact (zFin_feasible_iff_ce v y).mp ⟨hfeas', hnn'⟩
    have hz_w : ∑ i : Fin n, w i * payoff v y i ≤ ∑ i : Fin n, w i * payoff v z i := hz_opt y hy_ce
    have hz_obj : ∑ p : Fin (m ^ n), icObj v w p * zOnFin z p = -∑ i : Fin n, w i * payoff v z i :=
      icObj_sum_eq_neg_weighted v w z
    have hy_obj : ∑ p : Fin (m ^ n), icObj v w p * yFin p = -∑ i : Fin n, w i * payoff v y i := by
      calc
        ∑ p : Fin (m ^ n), icObj v w p * yFin p
          = ∑ p : Fin (m ^ n), icObj v w p * (y ((profEquiv n m).symm p)) := by
              refine Finset.sum_congr rfl (fun p _ => ?_)
              simp [y]
          _ = -∑ i : Fin n, w i * payoff v y i := by
              simpa [zOnFin] using icObj_sum_eq_neg_weighted v w y
    rw [hz_obj, hy_obj]
    exact neg_le_neg hz_w
  obtain ⟨u, hu_du, hu_row, _hu_col⟩ :=
    complementary_slackness_de_dualidade_forte (icRowA v) icRowB (icObj v w) hxA hxnn hx_opt
  let α : Fin n → Fin m → Fin m → ℝ := fun i a_i d_i => u (Sum.inl (i, a_i, d_i))
  refine ⟨α, ?_, ?_⟩
  · intro i a_i d_i
    exact hu_du.1 (Sum.inl (i, a_i, d_i))
  · intro i a_i d_i
    have hcs := hu_row (Sum.inl (i, a_i, d_i))
    rw [icRowA_sum_eq_neg v z i a_i d_i, icRowB_ic, sub_zero] at hcs
    have hzero : u (Sum.inl (i, a_i, d_i)) * icConstraint v i a_i d_i z = 0 := by
      have hneg : -(icConstraint v i a_i d_i z * u (Sum.inl (i, a_i, d_i))) = 0 := by
        rw [← neg_mul]
        exact hcs
      have hzero' : icConstraint v i a_i d_i z * u (Sum.inl (i, a_i, d_i)) = 0 :=
        neg_eq_zero.mp hneg
      rw [mul_comm] at hzero'
      exact hzero'
    simpa [α] using hzero

/-! ### Lema 3 (direção ≤) na forma somada do artigo -/

/-- **Lema 3** (forma somada, direção ≤): se `z` é um equilíbrio correlacionado,
    a soma `∑_i ∑_{a_i} ∑_{d_i} w_i α_i(d_i | a_i) · icConstraint ≤ 0` (os pesos
    `w`, `α` são não-negativos). Já disponível como `incentiveTerm_nonpos`. -/
lemma incentiveTerm_sum_nonpos {n m : ℕ} (v : Fin n → Profile n m → ℝ)
    (z : Profile n m → ℝ) (hz : CorrelatedEquilibrium v z)
    (w : Fin n → ℝ) (α : Fin n → Fin m → Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hα : ∀ i a_i d_i, 0 ≤ α i a_i d_i) :
    (∑ i : Fin n, ∑ a_i : Fin m, ∑ d_i : Fin m,
        w i * α i a_i d_i * icConstraint v i a_i d_i z) ≤ 0 :=
  incentiveTerm_nonpos v z hz w α hw hα

end

end OstroySong

end LeanPlaneconProject
