import LeanPlaneconProject.OstroySongModel
import LeanPlaneconProject.OstroySongLindahlWelfare
import LeanPlaneconProject.OstroySongLindahlCEWelfare
import LeanPlaneconProject.OstroySongMonopolyCE
import LeanPlaneconProject.OstroySongICDuality
import LeanPlaneconProject.OstroySongIR
import LeanPlaneconProject.OstroySongUnweightedLindahl

open scoped BigOperators

/-! # Ostroy & Song (2006) — prova do artigo (ordem das provas do artigo)

    Este módulo é o **ponto de entrada** da formalização do artigo
    *Correlated Equilibrium and the Pricing of Public Goods* (Ostroy & Song,
    2006). Ele importa os módulos que contêm as provas e as re-apresenta, na
    **mesma ordem em que aparecem no artigo**, como teoremas com a numeração
    original. Cada prova é a referência direta ao resultado já demonstrado no
    módulo correspondente — nada é recriado aqui.

    ## Sumário artigo → Lean

    ### Seção 2.1 — bens públicos sem restrições de incentivo
    * Definições 3–4 (eficiência / eficiência ponderada):
      `efficient_of_weighted_max`, `weighted_max_of_efficient`.
    * **Lema 1** (solução dual com `p_i·z = 0`): `lemma1_lindahl_price_dot_zero`.
    * **Teorema 1** (primeiro e segundo teoremas do bem-estar):
      `theorem1_second_welfare`, `theorem1_first_welfare`.

    ### Seção 2.3 — equilíbrio correlacionado e bens públicos
    * **Lema 2** (solução dual com `p_i·z = 0`, com IC): `lemma2_ic_price_dot_zero`.
    * **Lema 3** (termo de incentivo ≤ 0; igualdade no ótimo):
      `lemma3_incentive_nonpos`, `lemma3_complementary_slackness`.
    * **Teorema 2** (primeiro e segundo teoremas do bem-estar com IC, via
      `CELindahlEquilibrium`): `theorem2_second_welfare_ic`,
      `theorem2_first_welfare_ic`.

    ### Seção 3 — ofertante monopolista de equilíbrio correlacionado
    * **Teorema 3** (monopólio ⟹ pior CE): `theorem3_monopoly_worst_ce`.
    * **Proposição 1** (IR ativa ⟹ receita = excedente total):
      `proposition1_ir_surplus`.
    * **Proposição 2** (relação entre `β` e `v_i·z` sob IR ativa):
      `proposition2_ir_beta`.

    ### Renormalização pela utilidade marginal da renda
    * `renormalization_marginal_utility_of_income`. -/

namespace LeanPlaneconProject

namespace OstroySong

namespace Article

/-! ## Seção 2.1 — eficiência e preços de Lindahl (sem IC) -/

/-- **Definições 3–4**: todo maximizador ponderado com pesos estritamente
    positivos é eficiente (Pareto-ótimo). -/
theorem efficient_of_weighted_max {n : ℕ} {A : Type*} [Fintype A]
    (v : Fin n → A → ℝ) (w : Fin n → ℝ) (hw_pos : ∀ i, 0 < w i)
    (z : A → ℝ) (hz : WeightedMax v w z) : Efficient v z :=
  efficient_of_weightedMax v w hw_pos z hz

/-- **Definições 3–4**: todo eficiente é maximizador de uma soma ponderada com
    pesos não-negativos não-nulos. -/
theorem weighted_max_of_efficient {n : ℕ} {A : Type*} [Fintype A] (hn : Nonempty (Fin n))
    (v : Fin n → A → ℝ) (z : A → ℝ) (hz : Efficient v z) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧ WeightedMax v w z :=
  weightedMax_of_efficient hn v z hz

/-- **Lema 1**: para todo `λ ≫ 0` e `z` eficiente associado a `λ`, existe uma
    solução dual com `p_i·z = 0` (aqui, o preço de Lindahl explícito
    `p_i(a) = w_i (v_i(a) − v_i·z)` já satisfaz `p_i·z = 0`). -/
theorem lemma1_lindahl_price_dot_zero {n : ℕ} {A : Type*} [Fintype A]
    (v : Fin n → A → ℝ) (w : Fin n → ℝ) (z : A → ℝ) (hz : z ∈ Simplex A) (i : Fin n) :
    dot (lindahlPrice v w z i) z = 0 :=
  lindahlPrice_dot_zero v w z hz i

/-- **Teorema 1 (segundo teorema do bem-estar)**: todo maximizador ponderado
    (eficiente) é um equilíbrio de Lindahl ponderado. -/
theorem theorem1_second_welfare {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (v : Fin n → A → ℝ) (w : Fin n → ℝ) (z : A → ℝ) (hz : WeightedMax v w z) :
    ∃ p : Fin n → A → ℝ, WeightedLindahlEquilibrium v w z p :=
  second_welfare_theorem v w z hz

/-- **Teorema 1 (primeiro teorema do bem-estar)**: todo equilíbrio de Lindahl
    ponderado (com `w ≫ 0`) é eficiente. -/
theorem theorem1_first_welfare {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (v : Fin n → A → ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (z : A → ℝ) (p : Fin n → A → ℝ) (hL : WeightedLindahlEquilibrium v w z p) :
    Efficient v z :=
  first_welfare_theorem v w hw z p hL

/-! ## Seção 2.3 — equilíbrio correlacionado e bens públicos -/

/-- **Lema 2**: para `λ ≫ 0` e `z` eficiente associado a `λ`, existe solução dual
    com `p_i·z = 0` (prova idêntica à do Lema 1). -/
theorem lemma2_ic_price_dot_zero {n : ℕ} {A : Type*} [Fintype A]
    (v : Fin n → A → ℝ) (w : Fin n → ℝ) (z : A → ℝ) (hz : z ∈ Simplex A) (i : Fin n) :
    dot (lindahlPrice v w z i) z = 0 :=
  lindahlPrice_dot_zero v w z hz i

/-- **Lema 3 (direção ≤)**: se `z` é um equilíbrio correlacionado, a soma
    ponderada dos termos de incentivo é ≤ 0 (os pesos `w`, `α` são ≥ 0). -/
theorem lemma3_incentive_nonpos {n m : ℕ} (v : Fin n → Profile n m → ℝ)
    (z : Profile n m → ℝ) (hz : CorrelatedEquilibrium v z)
    (w : Fin n → ℝ) (α : Fin n → Fin m → Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hα : ∀ i a_i d_i, 0 ≤ α i a_i d_i) :
    (∑ i : Fin n, ∑ a_i : Fin m, ∑ d_i : Fin m,
        w i * α i a_i d_i * icConstraint v i a_i d_i z) ≤ 0 :=
  incentiveTerm_sum_nonpos v z hz w α hw hα

/-- **Lema 3 (igualdade no ótimo)**: se `z` maximiza a soma ponderada restrita aos
    equilíbrios correlacionados, a folga complementar das restrições IC é nula
    (existe `α ≥ 0` com `α_i(d_i | a_i) · icConstraint = 0`). -/
theorem lemma3_complementary_slackness {n m : ℕ} (v : Fin n → Profile n m → ℝ)
    (w : Fin n → ℝ) (z : Profile n m → ℝ)
    (hz_ce : CorrelatedEquilibrium v z)
    (hz_opt : ∀ y : Profile n m → ℝ, CorrelatedEquilibrium v y →
        ∑ i : Fin n, w i * payoff v y i ≤ ∑ i : Fin n, w i * payoff v z i) :
    ∃ α : Fin n → Fin m → Fin m → ℝ,
      (∀ i a_i d_i, 0 ≤ α i a_i d_i) ∧
      (∀ i a_i d_i, α i a_i d_i * icConstraint v i a_i d_i z = 0) :=
  ic_complementary_slackness v w z hz_ce hz_opt

/-- **Teorema 2 (segundo teorema do bem-estar com IC)**: todo equilíbrio
    correlacionado que maximiza a soma ponderada restrita aos CEs (eficiente
    restrito) é um equilíbrio de Lindahl do jogo com equilíbrio correlacionado. -/
theorem theorem2_second_welfare_ic {n m : ℕ} (v : Fin n → Profile n m → ℝ)
    (w : Fin n → ℝ) (z : Profile n m → ℝ) (hz_ce : CorrelatedEquilibrium v z)
    (hz_opt : ∀ y : Profile n m → ℝ, CorrelatedEquilibrium v y →
      ∑ i : Fin n, w i * payoff v y i ≤ ∑ i : Fin n, w i * payoff v z i) :
    ∃ p : Fin n → Profile n m → ℝ, CELindahlEquilibrium v w z p :=
  second_welfare_theorem_ic v w z hz_ce hz_opt

/-- **Teorema 2 (primeiro teorema do bem-estar com IC)**: todo equilíbrio de
    Lindahl do jogo com equilíbrio correlacionado (com `w ≫ 0`) é eficiente
    restrito. -/
theorem theorem2_first_welfare_ic {n m : ℕ} (v : Fin n → Profile n m → ℝ)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (z : Profile n m → ℝ)
    (p : Fin n → Profile n m → ℝ) (hL : CELindahlEquilibrium v w z p) :
    ConstrainedEfficient v z :=
  first_welfare_theorem_ic v w hw z p hL

/-! ## Seção 3 — ofertante monopolista de equilíbrio correlacionado -/

/-- **Teorema 3**: o monopolista regulado maximiza a receita implementando o
    **pior** equilíbrio correlacionado (minimiza `∑_i v_i·z`). -/
theorem theorem3_monopoly_worst_ce {n m : ℕ} [Nonempty (Profile n m)]
    (v : Fin n → Profile n m → ℝ) (β : ℝ) (hβ : 0 < β)
    (z : Profile n m → ℝ) (hz : IsWorstCE v z) :
    ∀ z', CorrelatedEquilibrium v z' →
      (∑ i : Fin n, monopolyRevenue v z' β i) ≤ ∑ i : Fin n, monopolyRevenue v z β i :=
  third_theorem v β hβ z hz

/-- **Proposição 1**: sob racionalidade individual ativa, a receita total do
    monopolista é o excedente total `∑_i v_i·z` (crescente na utilidade total —
    logo melhor CE, o oposto do Teorema 3). -/
theorem proposition1_ir_surplus {n m : ℕ} [Nonempty (Profile n m)]
    (v : Fin n → Profile n m → ℝ) (z : Profile n m → ℝ) (β : ℝ)
    (hz : z ∈ Simplex (Profile n m))
    (hIR : ∀ i : Fin n, IRBinding v (monopolyPrice v z β) z i) :
    (∑ i : Fin n, monopolyRevenue v z β i) = ∑ i : Fin n, payoff v z i :=
  prop1_total_revenue_eq_surplus v z β hz hIR

/-- **Proposição 2**: sob racionalidade individual ativa,
    `β = max_a v_i(a) / (max_a v_i(a) − v_i·z) − 1`. -/
theorem proposition2_ir_beta {n m : ℕ} [Nonempty (Profile n m)]
    (v : Fin n → Profile n m → ℝ) (z : Profile n m → ℝ) (β : ℝ) (i : Fin n)
    (hIR : monopolyRevenue v z β i = payoff v z i)
    (hne : maxPayoff v i - payoff v z i ≠ 0) :
    β = maxPayoff v i / (maxPayoff v i - payoff v z i) - 1 :=
  prop2_beta v z β i hIR hne

/-! ## Renormalização pela utilidade marginal da renda -/

/-- **Renormalização**: o equilíbrio de Lindahl ponderado (preços `p`) equivale
    ao não-ponderado (preços `p/w`), para `w ≫ 0`; o peso `w_i` é a utilidade
    marginal da renda do jogador `i`. -/
theorem renormalization_marginal_utility_of_income {n : ℕ} {A : Type*} [Fintype A]
    (v : Fin n → A → ℝ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (z : A → ℝ) (p : Fin n → A → ℝ) :
    WeightedLindahlEquilibrium v w z p ↔ UnweightedLindahlEquilibrium v w z (renormalizedPrice w p) :=
  unweightedLindahl_iff_weighted v w hw z p

end Article

end OstroySong

end LeanPlaneconProject
