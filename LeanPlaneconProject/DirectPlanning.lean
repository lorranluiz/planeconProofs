import LeanPlaneconProject.LeontiefModel
import Mathlib.Tactic

open scoped BigOperators Matrix
open Finset

/-! # Planificação Econômica Direta — identidades do cálculo direto

    Formaliza a parte **estática** do artigo *Planificação Econômica Direta*
    (HTML), Seção II: o cálculo direto do esforço social e o teto legal de
    trabalho, a versão setorial do teto, o índice de excesso/falta de
    trabalhadores e o ajuste opcional de remuneração.

    Conteúdo (Eqs. do artigo):

    * `averageWorkday`: `J* = H*/L` (Eq. 3);
    * `sectorLabor` + `sum_sectorLabor`: `H*_i = t_i x_i` e `∑ H*_i = H*`
      (Eqs. 4–5);
    * `sectorWorkday` + `sum_weighted_sectorWorkday`: `J*_i = H*_i/L_i` e a
      média ponderada `∑ L_i J*_i = ∑ H*_i` (Eqs. 6–7);
    * `sectorIndex` + `sectorIndex_eq` + `sum_sectorIndex_weighted`:
      `ρ_i = J*_i/J*`, a igualdade com `(H*_i/H*)/(L_i/L)` e `∑ L_i ρ_i = L`
      (Eqs. 8–9);
    * `weightedMean`, `adjustedRate`, `remuneration_normalization`: a
      remuneração normalizada `∑ H*_i r_i = h_w H*` (Eqs. 10–11);
    * `shortfall`, `totalDemand`, `totalSupply`, `totalShortfall`,
      `shortageRate` e os lemas do Mapa de Demanda (Eqs. 16–17).

    Adiado para etapas posteriores: a condição dinâmica `e(t)` (Eq. 13), a
    máquina de estados (Seção III) e a cadeia tributária recursiva (Eq. 15). -/

namespace LeanPlaneconProject

namespace DirectPlanning

open Leontief

noncomputable section

/-! ## A jornada média socialmente necessária -/

/-- **Jornada média socialmente necessária** (Eq. 3): `J* = H*/L`, o teto legal
    de trabalho resultante do esforço total `H*` dividido pelos trabalhadores. -/
def averageWorkday {n : ℕ} (t : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    (L : ℝ) [Invertible (leontiefMatrix A)] : ℝ :=
  totalLabor t A y / L

/-! ## Versão setorial do teto (Eqs. 4–7) -/

/-- **Esforço direto do setor** `i` (Eq. 4): `H*_i = t_i x_i`. -/
def sectorLabor {n : ℕ} (t : Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  t i * x i

/-- **Eq. 5**: a soma dos esforços setoriais reproduz o esforço total
    `∑_i H*_i = H* = tᵀ (I−A)⁻¹ y`. -/
theorem sum_sectorLabor {n : ℕ} (t : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) [Invertible (leontiefMatrix A)] :
    (∑ i : Fin n, sectorLabor t (totalProduction A y) i) = totalLabor t A y := rfl

/-- **Teto setorial** (Eq. 6): `J*_i = H*_i / L_i`. -/
def sectorWorkday {n : ℕ} (H L : Fin n → ℝ) (i : Fin n) : ℝ :=
  H i / L i

/-- **Eq. 7 (núcleo)**: `∑_i L_i J*_i = ∑_i H*_i`, ou seja, a soma dos tetos
    setoriais ponderada pelos trabalhadores é o esforço total (para `L_i ≠ 0`). -/
lemma sum_weighted_sectorWorkday {n : ℕ} (H L : Fin n → ℝ) (hL : ∀ i, L i ≠ 0) :
    (∑ i : Fin n, L i * sectorWorkday H L i) = ∑ i : Fin n, H i := by
  dsimp [sectorWorkday]
  exact Finset.sum_congr rfl (fun i _ => mul_div_cancel₀ (H i) (hL i))

/-! ## Índice setorial de excesso/falta de trabalhadores (Eqs. 8–9) -/

/-- **Índice setorial** (Eq. 8, primeira forma): `ρ_i = J*_i / J*`. -/
def sectorIndex {n : ℕ} (H L : Fin n → ℝ) (Htot Ltot : ℝ) (i : Fin n) : ℝ :=
  sectorWorkday H L i / (Htot / Ltot)

/-- **Eq. 8**: `ρ_i = J*_i/J* = (H*_i/H*)/(L_i/L)` — as duas formas coincidem. -/
lemma sectorIndex_eq {n : ℕ} (H L : Fin n → ℝ) (Htot Ltot : ℝ) (i : Fin n)
    (hLi : L i ≠ 0) (hHtot : Htot ≠ 0) (hLtot : Ltot ≠ 0) :
    sectorIndex H L Htot Ltot i = (H i / Htot) / (L i / Ltot) := by
  dsimp [sectorIndex, sectorWorkday]
  field_simp [hLi, hHtot, hLtot]

/-- **Eq. 9**: `∑_i L_i ρ_i = L`, isto é, os desvios de `ρ_i` em torno de 1 se
    compensam na média ponderada pelos trabalhadores. -/
lemma sum_sectorIndex_weighted {n : ℕ} (H L : Fin n → ℝ) (Htot Ltot : ℝ)
    (hHtot : Htot ≠ 0) (hLtot : Ltot ≠ 0) (hL : ∀ i, L i ≠ 0)
    (hHsum : (∑ i : Fin n, H i) = Htot) :
    (∑ i : Fin n, L i * sectorIndex H L Htot Ltot i) = Ltot := by
  calc
    (∑ i : Fin n, L i * sectorIndex H L Htot Ltot i)
      = ∑ i : Fin n, L i * sectorWorkday H L i * (Ltot / Htot) := by
          dsimp [sectorIndex]
          apply Finset.sum_congr rfl
          intro i _
          field_simp [hHtot, hLtot]
    _ = (∑ i : Fin n, L i * sectorWorkday H L i) * (Ltot / Htot) := by
          rw [← Finset.sum_mul]
    _ = (∑ i : Fin n, H i) * (Ltot / Htot) := by
          rw [sum_weighted_sectorWorkday H L hL]
    _ = Htot * (Ltot / Htot) := by rw [hHsum]
    _ = Ltot := by field_simp [hHtot]

/-! ## Ajuste opcional de remuneração (Eqs. 10–11) -/

/-- Média ponderada de `g(ρ_j)` pela participação `H_j`: `ḡ = (1/H*) ∑ H_j g(ρ_j)`. -/
def weightedMean {n : ℕ} (H g : Fin n → ℝ) : ℝ :=
  (∑ j : Fin n, H j * g j) / (∑ j : Fin n, H j)

/-- Taxa ajustada de certificados por hora no setor `i`: `r_i = h_w g(ρ_i)/ḡ`. -/
def adjustedRate (hw gbar : ℝ) (g : Fin n → ℝ) (i : Fin n) : ℝ :=
  hw * g i / gbar

/-- **Eq. 11**: a normalização faz o total de certificados emitidos ser
    exatamente `h_w H*` (redistributivo, não inflacionário). -/
lemma remuneration_normalization {n : ℕ} (H g : Fin n → ℝ) (hw : ℝ)
    (hH : (∑ j : Fin n, H j) ≠ 0) (hgbar : weightedMean H g ≠ 0) :
    (∑ i : Fin n, H i * adjustedRate hw (weightedMean H g) g i) = hw * (∑ j : Fin n, H j) := by
  have hsum : (∑ i : Fin n, H i * g i) = (∑ j : Fin n, H j) * weightedMean H g := by
    dsimp [weightedMean]
    field_simp [hH]
  calc
    (∑ i : Fin n, H i * adjustedRate hw (weightedMean H g) g i)
      = ∑ i : Fin n, (hw / weightedMean H g) * (H i * g i) := by
          dsimp [adjustedRate]
          apply Finset.sum_congr rfl
          intro i _
          field_simp [hgbar]
    _ = (hw / weightedMean H g) * (∑ i : Fin n, H i * g i) := by
          rw [Finset.mul_sum]
    _ = (hw / weightedMean H g) * ((∑ j : Fin n, H j) * weightedMean H g) := by
          rw [hsum]
    _ = hw * (∑ j : Fin n, H j) := by field_simp [hgbar]

/-! ## Mapa de Demanda (Eqs. 16–17) -/

/-- Insuficiência do enlace `i → j`: `Δ_ij = q_ij − s_ij`. -/
def shortfall {n : ℕ} (q s : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  q i j - s i j

/-- Demanda total do produto `i`: `D_i = ∑_j q_ij`. -/
def totalDemand {n : ℕ} (q : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, q i j

/-- Atendimento total do produto `i`: `S_i = ∑_j s_ij`. -/
def totalSupply {n : ℕ} (s : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, s i j

/-- Insuficiência total do produto `i`: `Δ_i = D_i − S_i`. -/
def totalShortfall {n : ℕ} (q s : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  totalDemand q i - totalSupply s i

/-- Taxa de escassez do produto `i`: `E_i = Δ_i / D_i`. -/
def shortageRate {n : ℕ} (q s : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  totalShortfall q s i / totalDemand q i

/-- **Eq. 16**: a insuficiência total é a soma das insuficiências por enlace. -/
lemma totalShortfall_eq_sum {n : ℕ} (q s : Fin n → Fin n → ℝ) (i : Fin n) :
    totalShortfall q s i = ∑ j : Fin n, shortfall q s i j := by
  dsimp [totalShortfall, totalDemand, totalSupply, shortfall]
  rw [← Finset.sum_sub_distrib]

/-- A insuficiência é não-negativa quando o fornecimento não excede a demanda. -/
lemma shortfall_nonneg {n : ℕ} (q s : Fin n → Fin n → ℝ) (h : ∀ i j, s i j ≤ q i j)
    (i j : Fin n) : 0 ≤ shortfall q s i j := by
  dsimp [shortfall]
  exact sub_nonneg.mpr (h i j)

/-- A insuficiência total é não-negativa quando cada enlace tem `s ≤ q`. -/
lemma totalShortfall_nonneg {n : ℕ} (q s : Fin n → Fin n → ℝ) (h : ∀ i j, s i j ≤ q i j)
    (i : Fin n) : 0 ≤ totalShortfall q s i := by
  rw [totalShortfall_eq_sum]
  exact Finset.sum_nonneg (fun j _ => shortfall_nonneg q s h i j)

end

end DirectPlanning

end LeanPlaneconProject
