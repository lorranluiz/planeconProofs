import LeanPlaneconProject.OstroySongMonopolyCE

open scoped BigOperators

/-! # Ostroy & Song (2006) — Seção 3.3: racionalidade individual (Proposições 1–2)

    Formaliza a "racionalidade individual" (IR) revisitada da Seção 3.3. No
    problema do monopolista regulado (Assunção 2), a extração ilimitada de
    excedente já é impossível porque o preço é limitado por cima por
    `(1 + β)·[max_a v_i(a) − v_i·z]`. A IR só se torna **ativa** (binding)
    quando a utilidade líquida é nula.

    Conteúdo:

    * `IndividualRationality` (Assunção 1): `v_i·z − p_i·z ≥ 0`;
    * `IRBinding`: IR ativa para o jogador `i` (`v_i·z − p_i·z = 0`);
    * `monopolyPrice_dot_eq_revenue`: `p_i·z = I_i` (o preço de monopólio
      cobrado em expectativa é exatamente a receita);
    * `ir_binding_iff_revenue_eq_payoff` e `prop1_total_revenue_eq_surplus`
      (**Proposição 1**): sob IR ativa, a receita é o excedente total
      `∑_i v_i·z`, logo **crescente** na soma das utilidades (o oposto do
      Teorema 3, que implementa o pior CE);
    * `prop2_beta` (**Proposição 2**): sob IR ativa,
      `β = max_a v_i(a) / (max_a v_i(a) − v_i·z) − 1`. -/

namespace LeanPlaneconProject

namespace OstroySong

noncomputable section

/-! ### Assunção 1: racionalidade individual -/

/-- **Racionalidade individual** (Assunção 1): a utilidade líquida de cada
    jogador é não-negativa, `v_i·z − p_i·z ≥ 0`. -/
def IndividualRationality {A : Type*} [Fintype A] (v : Fin n → A → ℝ) (p : Fin n → A → ℝ)
    (z : A → ℝ) : Prop :=
  ∀ i : Fin n, 0 ≤ payoff v z i - dot (p i) z

/-- **Racionalidade individual ativa** (binding) para o jogador `i`:
    `v_i·z − p_i·z = 0` (o monopolista extrai todo o excedente de `i`). -/
def IRBinding {A : Type*} [Fintype A] (v : Fin n → A → ℝ) (p : Fin n → A → ℝ)
    (z : A → ℝ) (i : Fin n) : Prop :=
  payoff v z i - dot (p i) z = 0

/-! ### O preço de monopólio cobrado em expectativa é a receita -/

/-- Para `z ∈ Simplex`, `p_i·z = I_i = monopolyRevenue`: o preço de monopólio
    `p_i(a) = v_i(a) − v_i·z + I_i` cobrado em expectativa é exatamente a
    receita extraída `I_i`. -/
lemma monopolyPrice_dot_eq_revenue {n m : ℕ} [Nonempty (Profile n m)]
    (v : Fin n → Profile n m → ℝ) (z : Profile n m → ℝ) (β : ℝ) (i : Fin n)
    (hz : z ∈ Simplex (Profile n m)) :
    dot (monopolyPrice v z β i) z = monopolyRevenue v z β i := by
  classical
  have h1 : ∑ a : Profile n m, v i a * z a = payoff v z i := rfl
  have h2 : ∑ a : Profile n m, payoff v z i * z a = payoff v z i := by
    rw [← Finset.mul_sum, hz.2, mul_one]
  have h3 : ∑ a : Profile n m, monopolyRevenue v z β i * z a = monopolyRevenue v z β i := by
    rw [← Finset.mul_sum, hz.2, mul_one]
  calc
    dot (monopolyPrice v z β i) z
      = ∑ a : Profile n m, (v i a - payoff v z i + monopolyRevenue v z β i) * z a := rfl
    _ = ∑ a : Profile n m, (v i a * z a - payoff v z i * z a + monopolyRevenue v z β i * z a) := by
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = (∑ a : Profile n m, v i a * z a) - (∑ a : Profile n m, payoff v z i * z a)
          + (∑ a : Profile n m, monopolyRevenue v z β i * z a) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = payoff v z i - payoff v z i + monopolyRevenue v z β i := by rw [h1, h2, h3]
    _ = monopolyRevenue v z β i := by ring

/-! ### Proposição 1: sob IR ativa, a receita é o excedente total -/

/-- **Proposição 1 (caracterização)**: IR ativa para o jogador `i` equivale a
    `I_i = v_i·z` (a receita extraída é exatamente a utilidade). -/
lemma ir_binding_iff_revenue_eq_payoff {n m : ℕ} [Nonempty (Profile n m)]
    (v : Fin n → Profile n m → ℝ) (z : Profile n m → ℝ) (β : ℝ) (i : Fin n)
    (hz : z ∈ Simplex (Profile n m)) :
    IRBinding v (monopolyPrice v z β) z i ↔ monopolyRevenue v z β i = payoff v z i := by
  constructor
  · intro h
    have hd := monopolyPrice_dot_eq_revenue v z β i hz
    dsimp [IRBinding] at h
    rw [hd] at h
    linarith
  · intro h
    dsimp [IRBinding]
    rw [monopolyPrice_dot_eq_revenue v z β i hz, h]
    ring

/-- **Proposição 1**: sob IR ativa para todos os jogadores, a receita total do
    monopolista é o excedente total `∑_i v_i·z`. Como essa soma é **crescente**
    na utilidade total, o monopolista implementa um equilíbrio correlacionado
    com utilidade alta (melhor), não o pior — em contraste com o Teorema 3. -/
lemma prop1_total_revenue_eq_surplus {n m : ℕ} [Nonempty (Profile n m)]
    (v : Fin n → Profile n m → ℝ) (z : Profile n m → ℝ) (β : ℝ)
    (hz : z ∈ Simplex (Profile n m))
    (hIR : ∀ i : Fin n, IRBinding v (monopolyPrice v z β) z i) :
    (∑ i : Fin n, monopolyRevenue v z β i) = ∑ i : Fin n, payoff v z i := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact (ir_binding_iff_revenue_eq_payoff v z β i hz).mp (hIR i)

/-! ### Proposição 2: relação entre `β` e `v_i·z` sob IR ativa -/

/-- **Proposição 2**: sob racionalidade individual ativa (`I_i = v_i·z`), a
    regulamentação `β` satisfaz
    `β = max_a v_i(a) / (max_a v_i(a) − v_i·z) − 1`. -/
lemma prop2_beta {n m : ℕ} [Nonempty (Profile n m)]
    (v : Fin n → Profile n m → ℝ) (z : Profile n m → ℝ) (β : ℝ) (i : Fin n)
    (hIR : monopolyRevenue v z β i = payoff v z i)
    (hne : maxPayoff v i - payoff v z i ≠ 0) :
    β = maxPayoff v i / (maxPayoff v i - payoff v z i) - 1 := by
  have hβ : β * (maxPayoff v i - payoff v z i) = payoff v z i := by
    simpa [monopolyRevenue] using hIR
  calc
    β = (β * (maxPayoff v i - payoff v z i)) / (maxPayoff v i - payoff v z i) := by
          exact (mul_div_cancel_right₀ β hne).symm
    _ = payoff v z i / (maxPayoff v i - payoff v z i) := by rw [hβ]
    _ = maxPayoff v i / (maxPayoff v i - payoff v z i) - 1 := by
          field_simp [hne]
          ring

end

end OstroySong

end LeanPlaneconProject
