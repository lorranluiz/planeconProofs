import EconCSLib.GameTheory.StrategicGame.Basic
import EconCSLib.GameTheory.StrategicGame.NashEquilibrium
import Mathlib.Analysis.Convex.StdSimplex
import LeanPlaneconProject.OstroySongModel
import Mathlib.Tactic

open scoped BigOperators
open StrategicGame

/-! # Equilíbrio correlacionado geral (a 4ª âncora: mediação)

    Formaliza o **equilíbrio correlacionado** (Aumann 1974) para um jogo
    estratégico geral `StrategicGame N ℝ`, generalizando duas formalizações
    parciais já existentes:

    * a EconCSLib só tem o **CE degenerado** (`IsDegenerateCorrelatedEq σ =
      IsNashEquilibrium σ`, `nash_iff_degenerate_ce` por `Iff.rfl`);
    * o `OstroySong.CorrelatedEquilibrium` (Definição 5) é o CE geral, mas só
      para o jogo retangular `Fin n → Fin m`.

    Aqui definimos o CE geral (uma distribuição conjunta `μ` sobre perfis em que
    **obedecer à recomendação do mediador é ótimo**) e provamos:

    * `nash_iff_pointMass_ce` — um perfil puro é Nash **sse** sua massa pontual é
      CE (generaliza `nash_iff_degenerate_ce`);
    * `isCorrelatedEquilibrium_convex` — o conjunto dos CEs é convexo: o mediador
      pode **misturar** CEs (`a • μ + b • ν` é CE);
    * `correlatedEquilibrium_iff_isCE` — a ponte que mostra que o CE de Ostroy–Song
      **é exatamente** o CE geral do jogo retangular.

    É a âncora de **mediação** (Myerson 1986; Ostroy–Song 2006): o mediador
    recomenda ações privadas de um perfil sorteado de `μ`, e cada jogador,
    condicionado na sua recomendação, acha ótimo obedecer. -/

namespace LeanPlaneconProject

namespace CorrelatedEquilibrium

noncomputable section

section GeneralCE

variable {N : Type*} [Fintype N] [DecidableEq N]
variable (G : StrategicGame N ℝ) [∀ i : N, Fintype (G.strategy i)] [∀ i : N, DecidableEq (G.strategy i)]

/-! ## Definições -/

/-- O **kernel de incentivo** do desvio `s → s'` no perfil `σ`: o ganho de payoff
    do jogador `i` ao trocar a recomendação `s` por `s'` (anulado fora dos perfis
    em que `i` recebe `s`). -/
def icKernel (i : N) (s s' : G.strategy i) (σ : G.Profile) : ℝ :=
  if σ i = s then G.payoff (Function.update σ i s') i - G.payoff σ i else 0

/-- O **ganho esperado do desvio** `s → s'` sob a distribuição `μ`:
    `∑_σ icKernel(σ) · μ(σ)`. -/
def icGain (μ : G.Profile → ℝ) (i : N) (s s' : G.strategy i) : ℝ :=
  ∑ σ : G.Profile, icKernel G i s s' σ * μ σ

/-- **Equilíbrio correlacionado** (Aumann): `μ` é uma distribuição de probabilidade
    sobre perfis, e nenhum jogador ganha em desviar da recomendação (para todo
    jogador `i`, recomendação `s` e desvio `s'`, o ganho esperado do desvio é `≤ 0`). -/
def IsCorrelatedEquilibrium (μ : G.Profile → ℝ) : Prop :=
  μ ∈ stdSimplex ℝ G.Profile ∧
    ∀ i : N, ∀ s : G.strategy i, ∀ s' : G.strategy i, icGain G μ i s s' ≤ 0

/-- A **massa pontual** em `σ`: a distribuição degenerada que sorteia `σ` com
    probabilidade `1`. -/
def pointMass {A : Type*} [DecidableEq A] (σ : A) : A → ℝ :=
  fun τ => if τ = σ then 1 else 0

/-! ## Massa pontual e Nash (generaliza `nash_iff_degenerate_ce`) -/

/-- A massa pontual é uma distribuição de probabilidade. -/
lemma pointMass_mem_simplex (σ : G.Profile) : pointMass σ ∈ stdSimplex ℝ G.Profile := by
  constructor
  · intro τ
    by_cases h : τ = σ <;> simp [pointMass, h]
  · dsimp [pointMass]
    rw [Finset.sum_ite_eq' Finset.univ σ (fun _ => (1 : ℝ))]
    simp

/-- Sob a massa pontual, o ganho esperado do desvio reduz-se ao kernel no próprio
    perfil: `icGain (pointMass σ) = icKernel σ`. -/
lemma icGain_pointMass (σ : G.Profile) (i : N) (s s' : G.strategy i) :
    icGain G (pointMass σ) i s s' = icKernel G i s s' σ := by
  classical
  dsimp [icGain, pointMass]
  rw [Finset.sum_eq_single σ]
  · dsimp [icKernel]
    simp
  · intro τ _ hτ
    simp [hτ]
  · intro h
    exact (h (Finset.mem_univ σ)).elim

/-- **Nash ⟺ CE degenerado**: um perfil puro é equilíbrio de Nash se e somente se
    sua massa pontual é um equilíbrio correlacionado. -/
theorem nash_iff_pointMass_ce (σ : G.Profile) :
    IsNashEquilibrium G σ ↔ IsCorrelatedEquilibrium G (pointMass σ) := by
  classical
  constructor
  · intro hNash
    refine ⟨pointMass_mem_simplex G σ, ?_⟩
    intro i s s'
    rw [icGain_pointMass G σ i s s']
    dsimp [icKernel]
    by_cases h : σ i = s
    · simp [h]
      exact hNash i s'
    · simp [h]
  · intro hCE i s'
    have h := hCE.2 i (σ i) s'
    rw [icGain_pointMass G σ i (σ i) s'] at h
    simpa [icKernel] using h

/-! ## Convexidade (o mediador mistura CEs) -/

/-- Linearidade auxiliar: `∑_x K x · (a · μ x) = a · ∑_x K x · μ x`. -/
lemma sum_mul_smul_assoc {ι : Type*} [Fintype ι] (K μ : ι → ℝ) (a : ℝ) :
    (∑ x : ι, K x * (a * μ x)) = a * (∑ x : ι, K x * μ x) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- O ganho esperado do desvio é **linear** na distribuição. -/
lemma icGain_linear (μ ν : G.Profile → ℝ) (a b : ℝ) (i : N) (s s' : G.strategy i) :
    icGain G (fun σ => a * μ σ + b * ν σ) i s s' =
      a * icGain G μ i s s' + b * icGain G ν i s s' := by
  classical
  change (∑ σ : G.Profile, icKernel G i s s' σ * (a * μ σ + b * ν σ))
    = a * icGain G μ i s s' + b * icGain G ν i s s'
  calc
    (∑ σ : G.Profile, icKernel G i s s' σ * (a * μ σ + b * ν σ))
      = ∑ σ : G.Profile, (icKernel G i s s' σ * (a * μ σ) + icKernel G i s s' σ * (b * ν σ)) := by
          apply Finset.sum_congr rfl
          intro σ _
          ring
    _ = (∑ σ : G.Profile, icKernel G i s s' σ * (a * μ σ))
        + (∑ σ : G.Profile, icKernel G i s s' σ * (b * ν σ)) := Finset.sum_add_distrib
    _ = a * (∑ σ : G.Profile, icKernel G i s s' σ * μ σ)
        + b * (∑ σ : G.Profile, icKernel G i s s' σ * ν σ) := by
          rw [sum_mul_smul_assoc (icKernel G i s s') μ a, sum_mul_smul_assoc (icKernel G i s s') ν b]
    _ = a * icGain G μ i s s' + b * icGain G ν i s s' := rfl

/-- **O conjunto dos equilíbrios correlacionados é convexo**: se `μ` e `ν` são CEs
    e `a, b ≥ 0` com `a + b = 1`, então a mistura `a • μ + b • ν` é CE. (O mediador
    pode sortear entre CEs.) -/
theorem isCorrelatedEquilibrium_convex (μ ν : G.Profile → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hμ : IsCorrelatedEquilibrium G μ) (hν : IsCorrelatedEquilibrium G ν) :
    IsCorrelatedEquilibrium G (a • μ + b • ν) := by
  classical
  refine ⟨?_, ?_⟩
  · exact convex_stdSimplex ℝ G.Profile hμ.1 hν.1 ha hb hab
  · intro i s s'
    change icGain G (fun σ => a * μ σ + b * ν σ) i s s' ≤ 0
    rw [icGain_linear G μ ν a b i s s']
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos ha (hμ.2 i s s'))
      (mul_nonpos_of_nonneg_of_nonpos hb (hν.2 i s s'))

end GeneralCE

/-! ## Ponte: o CE de Ostroy–Song é o CE geral

    O jogo retangular `rectangularGame v` tem `n` jogadores, cada um com `m` ações,
    e payoffs `v i σ`. O `CorrelatedEquilibrium` de Ostroy–Song (Definição 5) é,
    literalmente, o CE geral desse jogo. -/

/-- O **jogo retangular** associado a payoffs `v : Fin n → (Fin n → Fin m) → ℝ`. -/
def rectangularGame {n m : ℕ} (v : Fin n → (Fin n → Fin m) → ℝ) : StrategicGame (Fin n) ℝ where
  strategy := fun _ => Fin m
  payoff σ i := v i σ

/-- Fintype das estratégias do jogo retangular (`Fin m`). -/
instance rectStratFintype {n m : ℕ} (v : Fin n → (Fin n → Fin m) → ℝ) :
    (i : Fin n) → Fintype ((rectangularGame v).strategy i) := by
  intro i
  change Fintype (Fin m)
  exact inferInstance

/-- DecidableEq das estratégias do jogo retangular (`Fin m`). -/
instance rectStratDecEq {n m : ℕ} (v : Fin n → (Fin n → Fin m) → ℝ) :
    (i : Fin n) → DecidableEq ((rectangularGame v).strategy i) := by
  intro i
  change DecidableEq (Fin m)
  exact inferInstance

/-- O ganho esperado do desvio no jogo retangular coincide com a soma IC da
    Definição 5 de Ostroy–Song. -/
lemma icGain_eq_ostroy {n m : ℕ} (v : Fin n → (Fin n → Fin m) → ℝ) (z : (Fin n → Fin m) → ℝ)
    (i : Fin n) (s s' : Fin m) :
    icGain (rectangularGame v) z i s s' =
      (∑ p' : Fin n → Fin m, if p' i = s then (v i (Function.update p' i s') - v i p') * z p' else 0) := by
  classical
  dsimp [icGain, icKernel, rectangularGame]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : σ i = s <;> simp [h]

/-- **Ponte**: o equilíbrio correlacionado de Ostroy–Song (Definição 5) é exatamente
    o equilíbrio correlacionado geral do jogo retangular. -/
theorem correlatedEquilibrium_iff_isCE {n m : ℕ} (v : Fin n → (Fin n → Fin m) → ℝ)
    (z : (Fin n → Fin m) → ℝ) :
    OstroySong.CorrelatedEquilibrium v z ↔ IsCorrelatedEquilibrium (rectangularGame v) z := by
  classical
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro i s s'
    rw [icGain_eq_ostroy v z i s s']
    exact h.2 i s s'
  · intro h
    refine ⟨h.1, ?_⟩
    intro i a_i d_i
    simpa [icGain_eq_ostroy v z i a_i d_i] using (h.2 i a_i d_i)

end

end CorrelatedEquilibrium

end LeanPlaneconProject
