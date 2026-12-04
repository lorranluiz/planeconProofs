import LeanPlaneconProject.OstroySongLindahlWelfare

open scoped BigOperators

/-! # Ostroy & Song (2006) — Teorema 2: bem-estar com equilíbrio correlacionado

    Provamos os **teoremas do bem-estar com incentivo** da Seção 2.3 do artigo:
    o ofertante do bem público agora só pode vender distribuições que sejam
    **equilíbrios correlacionados** (compatíveis por incentivos). O resultado é
    análogo ao Teorema 1, com a eficiência restrita ao conjunto dos equilíbrios
    correlacionados.

    Conteúdo:

    * `icConstraint`: a restrição de compatibilidade de incentivos de um
      desvio `a_i → d_i` como funcional linear em `z` (Definição 5);
    * `incentiveTerm_nonpos` (**Lema 3**): se `z` é um equilíbrio correlacionado,
      o "termo de incentivo" ponderado (por `w ≥ 0` e `α ≥ 0`) é ≤ 0;
    * `CELindahlEquilibrium` (Definição 6): equilíbrio de Lindahl do jogo com
      equilíbrio correlacionado, com a condição do ofertante restrita aos CEs;
    * `second_welfare_theorem_ic` e `first_welfare_theorem_ic` (**Teorema 2**). -/

namespace LeanPlaneconProject

namespace OstroySong

/-- A restrição de compatibilidade de incentivos do desvio `a_i → d_i`: a soma
    (sobre os perfis em que o jogador `i` recebe a recomendação `a_i`) do ganho
    esperado do desvio. -/
def icConstraint {n m : ℕ} (v : Fin n → Profile n m → ℝ) (i : Fin n) (a_i d_i : Fin m)
    (z : Profile n m → ℝ) : ℝ :=
  ∑ p' : Profile n m,
    if p' i = a_i then (v i (Function.update p' i d_i) - v i p') * z p' else 0

/-- **Lema 3** (Seção 2.3.1): se `z` é um equilíbrio correlacionado, então o
    "termo de incentivo" `∑ w_i α_i(d_i | a_i) · icConstraint` é ≤ 0 (cada
    restrição IC é ≤ 0 e os pesos `w`, `α` são ≥ 0). -/
lemma incentiveTerm_nonpos {n m : ℕ} (v : Fin n → Profile n m → ℝ)
    (z : Profile n m → ℝ) (hz : CorrelatedEquilibrium v z)
    (w : Fin n → ℝ) (α : Fin n → Fin m → Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hα : ∀ i a_i d_i, 0 ≤ α i a_i d_i) :
    (∑ i : Fin n, ∑ a_i : Fin m, ∑ d_i : Fin m,
        w i * α i a_i d_i * icConstraint v i a_i d_i z) ≤ 0 := by
  classical
  rcases hz with ⟨_, hz_ic⟩
  refine Finset.sum_nonpos (fun i _ => ?_)
  refine Finset.sum_nonpos (fun a_i _ => ?_)
  refine Finset.sum_nonpos (fun d_i _ => ?_)
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (hw i) (hα i a_i d_i)) (hz_ic i a_i d_i)

/-- Eficiência (Pareto) implica eficiência restrita (dentro dos equilíbrios
    correlacionados). -/
lemma constrainedEfficient_of_efficient {n m : ℕ} (v : Fin n → Profile n m → ℝ)
    (z : Profile n m → ℝ) (hz_ce : CorrelatedEquilibrium v z) (heff : Efficient v z) :
    ConstrainedEfficient v z := by
  refine ⟨hz_ce, ?_⟩
  intro z' hz'_ce hdom
  exact heff.2 z' hz'_ce.1 hdom

/-- **Equilíbrio de Lindahl do jogo com equilíbrio correlacionado** (Definição 6,
    na forma ponderada): `z` é um equilíbrio correlacionado, cada jogador maximiza
    `w_i·v_i·z − p_i·z`, o ofertante não obtém lucro positivo de nenhum equilíbrio
    correlacionado (`∑_i p_i·z' ≤ 0`), e `p_i·z = 0`. -/
def CELindahlEquilibrium {n m : ℕ} (v : Fin n → Profile n m → ℝ) (w : Fin n → ℝ)
    (z : Profile n m → ℝ) (p : Fin n → Profile n m → ℝ) : Prop :=
  CorrelatedEquilibrium v z ∧
    (∀ i, ∀ z', z' ∈ Simplex (Profile n m) →
      w i * payoff v z' i - dot (p i) z' ≤ w i * payoff v z i - dot (p i) z) ∧
    (∀ z', CorrelatedEquilibrium v z' → (∑ i : Fin n, dot (p i) z') ≤ 0) ∧
    (∀ i, dot (p i) z = 0)

/-- **Segundo Teorema do Bem-Estar com incentivo** (Teorema 2): todo equilíbrio
    correlacionado `z` que maximiza a soma ponderada restrita aos equilíbrios
    correlacionados (eficiente restrito) é um equilíbrio de Lindahl do jogo com
    equilíbrio correlacionado. O preço é o de Lindahl
    `p_i(a) = w_i (v_i(a) − v_i·z)`, derivado do FOC do dual. -/
theorem second_welfare_theorem_ic {n m : ℕ} (v : Fin n → Profile n m → ℝ) (w : Fin n → ℝ)
    (z : Profile n m → ℝ) (hz_ce : CorrelatedEquilibrium v z)
    (hz_opt : ∀ y : Profile n m → ℝ, CorrelatedEquilibrium v y →
      ∑ i : Fin n, w i * payoff v y i ≤ ∑ i : Fin n, w i * payoff v z i) :
    ∃ p : Fin n → Profile n m → ℝ, CELindahlEquilibrium v w z p := by
  classical
  let p : Fin n → Profile n m → ℝ := fun i a => w i * (v i a - payoff v z i)
  have hz_simp : z ∈ Simplex (Profile n m) := hz_ce.1
  have hdot : ∀ i z', z' ∈ Simplex (Profile n m) →
      dot (p i) z' = w i * (payoff v z' i - payoff v z i) := by
    intro i z' hz'
    calc
      dot (p i) z' = ∑ a : Profile n m, (w i * (v i a - payoff v z i)) * z' a := by rfl
      _ = w i * ∑ a : Profile n m, (v i a - payoff v z i) * z' a := by
          rw [Finset.mul_sum]
          simp only [mul_assoc]
      _ = w i * (∑ a : Profile n m, v i a * z' a - ∑ a : Profile n m, payoff v z i * z' a) := by
          congr 1
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro a _
          rw [sub_mul]
      _ = w i * (payoff v z' i - payoff v z i) := by
          congr 1
          rw [show payoff v z' i = ∑ a : Profile n m, v i a * z' a from rfl,
            ← Finset.mul_sum, hz'.2, mul_one]
  refine ⟨p, hz_ce, ?_, ?_, ?_⟩
  · intro i z' hz'
    have h := hdot i z' hz'
    rw [h]
    have hL : w i * payoff v z' i - w i * (payoff v z' i - payoff v z i) = w i * payoff v z i := by
      ring
    rw [hL]
    have hz0 : dot (p i) z = 0 := by
      rw [hdot i z hz_simp]
      ring
    rw [hz0, sub_zero]
  · intro z' hz'_ce
    have hle := hz_opt z' hz'_ce
    have hsum : (∑ i : Fin n, dot (p i) z') =
        (∑ i : Fin n, w i * payoff v z' i) - (∑ i : Fin n, w i * payoff v z i) := by
      calc
        (∑ i : Fin n, dot (p i) z') = ∑ i : Fin n, w i * (payoff v z' i - payoff v z i) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hdot i z' hz'_ce.1
        _ = ∑ i : Fin n, (w i * payoff v z' i - w i * payoff v z i) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
        _ = (∑ i : Fin n, w i * payoff v z' i) - (∑ i : Fin n, w i * payoff v z i) := by
            rw [← Finset.sum_sub_distrib]
    rw [hsum]
    linarith
  · intro i
    rw [hdot i z hz_simp]
    ring

/-- **Primeiro Teorema do Bem-Estar com incentivo** (Teorema 2): todo equilíbrio
    de Lindahl do jogo com equilíbrio correlacionado (com `w ≫ 0`) é eficiente
    restrito. -/
theorem first_welfare_theorem_ic {n m : ℕ} (v : Fin n → Profile n m → ℝ) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (z : Profile n m → ℝ) (p : Fin n → Profile n m → ℝ)
    (hL : CELindahlEquilibrium v w z p) : ConstrainedEfficient v z := by
  classical
  rcases hL with ⟨hz_ce, hopt, hsupp, hzero⟩
  refine ⟨hz_ce, ?_⟩
  intro z' hz'_ce hdom
  have hsum_le : (∑ i : Fin n, w i * payoff v z' i) ≤ ∑ i : Fin n, w i * payoff v z i := by
    have h1 : ∀ i, w i * payoff v z' i - dot (p i) z' ≤ w i * payoff v z i := by
      intro i
      have h := hopt i z' hz'_ce.1
      rwa [hzero i, sub_zero] at h
    have hsum1 : (∑ i : Fin n, (w i * payoff v z' i - dot (p i) z')) ≤
        ∑ i : Fin n, w i * payoff v z i := Finset.sum_le_sum (fun i _ => h1 i)
    have hsum_sub : (∑ i : Fin n, (w i * payoff v z' i - dot (p i) z')) =
        (∑ i : Fin n, w i * payoff v z' i) - (∑ i : Fin n, dot (p i) z') := by
      rw [← Finset.sum_sub_distrib]
    have hdot_nonpos : (∑ i : Fin n, dot (p i) z') ≤ 0 := hsupp z' hz'_ce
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
