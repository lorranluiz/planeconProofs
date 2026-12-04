import Mathlib

open scoped BigOperators

/-! # Ponte de confiança entre versões (importação de teoremas provados em outra versão)

    O kernel do Lean verifica cada prova contra uma versão específica da Mathlib.
    Duas versões (ex.: 4.30.0 e 4.29.0) não podem coexistir num mesmo projeto lake,
    e baixar a outra custaria mais ~6 GB de disco.

    Mas a **verdade matemática** de um teorema não depende da versão. Se ele foi
    provado na versão B, podemos "importar" essa verdade na versão A declarando o
    enunciado como `axiom`, documentando a fonte. Isso é exatamente o mecanismo de
    "fato confiável"/oráculo, e `#print axioms` audita quais fatos foram importados.
    Se um dia a prova for refeita nesta versão, troca-se o `axiom` por uma `theorem`
    (mesmo enunciado) e os dependentes continuam compilando, agora sem o axioma.

    **Exemplo**: os **Teoremas do Bem-Estar** (1º e 2º) são provados na biblioteca
    `danlyng/Econlib` (Mathlib 4.29.0), em `Econlib/Equilibrium/Welfare.lean`
    (`WalrasianEquilibrium.paretoOptimal`) e `Econlib/Equilibrium/SecondWelfare.lean`
    (`ParetoOptimal.exists_supporting_price`, que usa `geometric_hahn_banach_open_point`
    — o Hiperplano Separador). Aqui (Mathlib 4.30.0) os declaramos como axiomas, com
    hipóteses fiéis, e mostramos um uso. -/

namespace LeanPlaneconProject

/-- Cesta de consumo: um vetor de `L` mercadorias. -/
abbrev Bundle (L : ℕ) := Fin L → ℝ

/-- Alocação factível: o consumo agregado não excede a dotação agregada. -/
def Feasible {N L : ℕ} (x : Fin N → Bundle L) (e : Fin N → Bundle L) : Prop :=
  ∀ l, (∑ i : Fin N, x i l) ≤ ∑ i : Fin N, e i l

/-- Ótimo de Pareto: não há alocação factível que melhore fracamente todos e
    estritamente alguém (nesta forma utilitarista, "melhorar" = aumentar a utilidade). -/
def ParetoOptimal {N L : ℕ} (u : Fin N → Bundle L → ℝ) (x : Fin N → Bundle L)
    (e : Fin N → Bundle L) : Prop :=
  Feasible x e ∧
    ∀ y, Feasible y e → (∀ i, u i (x i) ≤ u i (y i)) → ∀ i, u i (x i) = u i (y i)

/-- Utilidade "regular": contínua, côncava (preferências convexas) e estritamente
    monotônica (que implica não-saciedade local). Corresponde a `RegularEconomy`
    da Econlib. -/
def RegularUtility {L : ℕ} (u : Bundle L → ℝ) : Prop :=
  Continuous u ∧ ConcaveOn ℝ Set.univ u ∧ ∀ x y, (∀ l, x l < y l) → u x < u y

/-- **1º Teorema do Bem-Estar** (importado da Econlib: `WalrasianEquilibrium.paretoOptimal`).
    Todo equilíbrio Walrasiano é Pareto-ótimo. -/
axiom first_welfare_theorem {N L : ℕ} (u : Fin N → Bundle L → ℝ) (e : Fin N → Bundle L)
    (x : Fin N → Bundle L) (p : Bundle L) :
    (∀ i, RegularUtility (u i)) → (∀ l, 0 ≤ p l) →
    (∀ i, (∀ y, (∀ l, 0 ≤ y l) → p ⬝ᵥ y ≤ p ⬝ᵥ e i → u i y ≤ u i (x i))) →
    Feasible x e → ParetoOptimal u x e

/-- **2º Teorema do Bem-Estar** (importado da Econlib: `ParetoOptimal.exists_supporting_price`).
    Todo ótimo de Pareto é suportado por preços não-negativos não-nulos. -/
axiom second_welfare_theorem {N L : ℕ} [Nonempty (Fin N)] (hL : 0 < L)
    (u : Fin N → Bundle L → ℝ) (e : Fin N → Bundle L) (x : Fin N → Bundle L)
    (hreg : ∀ i, RegularUtility (u i)) (hp : ParetoOptimal u x e) :
    ∃ p : Bundle L, (∀ l, 0 ≤ p l) ∧ (∃ l, 0 < p l) ∧
      ∀ i y, (∀ l, 0 ≤ y l) → u i (x i) < u i y → p ⬝ᵥ x i ≤ p ⬝ᵥ y

-- Exemplo de uso do teorema importado: extrair apenas a existência de um preço-suporte.
theorem support_price_exists {N L : ℕ} [Nonempty (Fin N)] (hL : 0 < L)
    (u : Fin N → Bundle L → ℝ) (e : Fin N → Bundle L) (x : Fin N → Bundle L)
    (hreg : ∀ i, RegularUtility (u i)) (hp : ParetoOptimal u x e) :
    ∃ p : Bundle L, (∀ l, 0 ≤ p l) ∧ (∃ l, 0 < p l) := by
  rcases second_welfare_theorem hL u e x hreg hp with ⟨p, h1, h2, _⟩
  exact ⟨p, h1, h2⟩

-- Auditoria: quais axiomas `support_price_exists` usa (deve listar os importados).
#check first_welfare_theorem
#check second_welfare_theorem
#print axioms support_price_exists

end LeanPlaneconProject
