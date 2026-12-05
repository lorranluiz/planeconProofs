import LeanPlaneconProject.OstroySongLindahlCEWelfare

open scoped BigOperators

/-! # Ostroy & Song (2006) — Teorema 3: monopólio ⟹ pior equilíbrio correlacionado

    Provamos o resultado da Seção 3 do artigo. Um ofertante monopolista de
    equilíbrio correlacionado, com preço regulado por `β > 0` (Assunção 2), tem
    receita ótima

      `I_i = β · (max_a v_i(a) − v_i·z)`,

    de modo que a receita total é `β · (∑_i max_a v_i(a) − ∑_i v_i·z)`. Como
    `∑_i max_a v_i(a)` é constante, maximizar a receita equivale a **minimizar**
    `∑_i v_i·z` — ou seja, implementar o **pior** equilíbrio correlacionado. -/

namespace LeanPlaneconProject

namespace OstroySong

/-- O maior payoff puro do jogador `i` (o máximo de `v_i` sobre os perfis). -/
noncomputable def maxPayoff {n m : ℕ} [Nonempty (Profile n m)] (v : Fin n → Profile n m → ℝ)
    (i : Fin n) : ℝ :=
  (Finset.univ.image (v i)).max' (Finset.univ_nonempty.image (v i))

/-- `maxPayoff v i` é uma cota superior de `v i a`. -/
lemma le_maxPayoff {n m : ℕ} [Nonempty (Profile n m)] (v : Fin n → Profile n m → ℝ)
    (i : Fin n) (a : Profile n m) : v i a ≤ maxPayoff v i := by
  dsimp [maxPayoff]
  exact Finset.le_max' (Finset.univ.image (v i)) (v i a)
    (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)

/-- Preço atuarialmente justo (lucro zero): `p̃_i(a) = v_i(a) − v_i·z`. -/
def afPrice {n m : ℕ} (v : Fin n → Profile n m → ℝ) (z : Profile n m → ℝ)
    (i : Fin n) (a : Profile n m) : ℝ :=
  v i a - payoff v z i

/-- O maior preço justo: `p_i(z) = max_a p̃_i(a) = maxPayoff v i − v_i·z`. -/
noncomputable def maxPrice {n m : ℕ} [Nonempty (Profile n m)] (v : Fin n → Profile n m → ℝ)
    (z : Profile n m → ℝ) (i : Fin n) : ℝ :=
  maxPayoff v i - payoff v z i

/-- A receita extraída do jogador `i` pelo monopolista regulado:
    `I_i = β · (maxPayoff v i − v_i·z)`. -/
noncomputable def monopolyRevenue {n m : ℕ} [Nonempty (Profile n m)] (v : Fin n → Profile n m → ℝ)
    (z : Profile n m → ℝ) (β : ℝ) (i : Fin n) : ℝ :=
  β * (maxPayoff v i - payoff v z i)

/-- O preço de monopólio: `p_i(a) = v_i(a) − v_i·z + I_i`. -/
noncomputable def monopolyPrice {n m : ℕ} [Nonempty (Profile n m)] (v : Fin n → Profile n m → ℝ)
    (z : Profile n m → ℝ) (β : ℝ) (i : Fin n) (a : Profile n m) : ℝ :=
  v i a - payoff v z i + monopolyRevenue v z β i

/-- O preço de monopólio satisfaz a regulação (Assunção 2):
    `p_i(a) ≤ (1+β) · maxPrice v z i`. -/
lemma monopoly_price_regulated {n m : ℕ} [Nonempty (Profile n m)] (v : Fin n → Profile n m → ℝ)
    (z : Profile n m → ℝ) (β : ℝ) (i : Fin n) (a : Profile n m) :
    monopolyPrice v z β i a ≤ (1 + β) * maxPrice v z i := by
  dsimp [monopolyPrice, monopolyRevenue, maxPrice]
  nlinarith [le_maxPayoff v i a]

/-- O passo 1 da prova: a utilidade líquida do jogador é constante em `a`
    (ele é indiferente), igual a `v_i·z − I_i`. -/
lemma monopoly_price_foc {n m : ℕ} [Nonempty (Profile n m)] (v : Fin n → Profile n m → ℝ)
    (z : Profile n m → ℝ) (β : ℝ) (i : Fin n) (a : Profile n m) :
    v i a - monopolyPrice v z β i a = payoff v z i - monopolyRevenue v z β i := by
  dsimp [monopolyPrice]
  ring

/-- O passo 2: a receita total do monopolista é
    `β · (∑_i maxPayoff v i − ∑_i v_i·z)`. -/
lemma monopoly_revenue_sum {n m : ℕ} [Nonempty (Profile n m)] (v : Fin n → Profile n m → ℝ)
    (z : Profile n m → ℝ) (β : ℝ) :
    (∑ i : Fin n, monopolyRevenue v z β i) =
      β * ((∑ i : Fin n, maxPayoff v i) - (∑ i : Fin n, payoff v z i)) := by
  dsimp [monopolyRevenue]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]

/-- O **pior** equilíbrio correlacionado: minimiza a soma das utilidades `∑ v_i·z`. -/
def IsWorstCE {n m : ℕ} (v : Fin n → Profile n m → ℝ) (z : Profile n m → ℝ) : Prop :=
  CorrelatedEquilibrium v z ∧
    ∀ z', CorrelatedEquilibrium v z' → (∑ i : Fin n, payoff v z i) ≤ ∑ i : Fin n, payoff v z' i

/-- **Teorema 3**: o monopolista regulado maximiza a receita implementando o
    **pior** equilíbrio correlacionado. -/
theorem third_theorem {n m : ℕ} [Nonempty (Profile n m)] (v : Fin n → Profile n m → ℝ)
    (β : ℝ) (hβ : 0 < β) (z : Profile n m → ℝ) (hz : IsWorstCE v z) :
    ∀ z', CorrelatedEquilibrium v z' →
      (∑ i : Fin n, monopolyRevenue v z' β i) ≤ ∑ i : Fin n, monopolyRevenue v z β i := by
  intro z' hz'
  rcases hz with ⟨_, hz_worst⟩
  have hsum_le : (∑ i : Fin n, payoff v z i) ≤ ∑ i : Fin n, payoff v z' i := hz_worst z' hz'
  rw [monopoly_revenue_sum v z' β, monopoly_revenue_sum v z β]
  apply mul_le_mul_of_nonneg_left _ hβ.le
  linarith

end OstroySong

end LeanPlaneconProject
