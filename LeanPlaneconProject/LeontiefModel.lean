import Mathlib.Data.Matrix.Invertible
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators Matrix

/-! # Modelo de Leontief (fundação compartilhada)

    Formaliza a álgebra de insumo-produto (Leontief) que é a base comum dos
    dois artigos de planificação econômica:

    * *Planificação Econômica Direta* (HTML): usa `x = (I−A)⁻¹ y`, o esforço
      total `H = tᵀ x` e os preços `p = tᵀ (I−A)⁻¹`;
    * *Cadeia de Demandas* (LaTeX): reformula o mesmo sistema com restrições
      bilaterais e, no ótimo, recupera `(I−A)x = y` e `(I−A)ᵀ λ = t`.

    Conteúdo:

    * `leontiefMatrix A = 1 − A`: a matriz de Leontief;
    * `totalProduction A y = (I−A)⁻¹ y`: a produção total que atende à demanda
      final `y` (Eq. 1 do artigo HTML);
    * `totalLabor t A y = tᵀ x`: o esforço de trabalho total (Eq. 2);
    * `laborPrice t A = tᵀ (I−A)⁻¹`: os preços como trabalho acumulado;
    * `leontief_eq`: a produção satisfaz `(I−A)x = y`;
    * `totalLabor_eq_laborPrice_dot`: a identidade valor-trabalho `H = p·y`.

    A invertibilidade de `(I−A)` é assumida como hipótese (decisão de projeto):
    as identidades são provadas condicionalmente a `[Invertible (I−A)]`. -/

namespace LeanPlaneconProject

namespace Leontief

/-- A matriz de Leontief: `I − A`, onde `A` é a matriz de coeficientes técnicos. -/
def leontiefMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) - A

/-- **Produção total** que atende à demanda final `y`: `x = (I−A)⁻¹ y`. -/
def totalProduction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    [Invertible (leontiefMatrix A)] : Fin n → ℝ :=
  (⅟(leontiefMatrix A)) *ᵥ y

/-- **Esforço de trabalho total** incorporado na produção: `H = tᵀ x`. -/
def totalLabor {n : ℕ} (t : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    [Invertible (leontiefMatrix A)] : ℝ :=
  t ⬝ᵥ totalProduction A y

/-- **Preços como trabalho acumulado**: `p = tᵀ (I−A)⁻¹`. -/
def laborPrice {n : ℕ} (t : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    [Invertible (leontiefMatrix A)] : Fin n → ℝ :=
  t ᵥ* (⅟(leontiefMatrix A))

/-- A produção total satisfaz a **equação de Leontief**: `(I−A)x = y`. -/
theorem leontief_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    [Invertible (leontiefMatrix A)] :
    leontiefMatrix A *ᵥ totalProduction A y = y := by
  dsimp [totalProduction]
  rw [Matrix.mulVec_mulVec y (leontiefMatrix A) (⅟(leontiefMatrix A)), mul_invOf_self]
  exact Matrix.one_mulVec y

/-- O esforço total em forma fechada: `H = tᵀ (I−A)⁻¹ y`. -/
theorem totalLabor_eq {n : ℕ} (t : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ)
    [Invertible (leontiefMatrix A)] :
    totalLabor t A y = t ⬝ᵥ (⅟(leontiefMatrix A)) *ᵥ y := rfl

/-- **Identidade valor-trabalho**: `H = p·y`, isto é, o esforço total é o produto
    dos preços-trabalho pela cesta de demanda final. -/
theorem totalLabor_eq_laborPrice_dot {n : ℕ} (t : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) [Invertible (leontiefMatrix A)] :
    totalLabor t A y = laborPrice t A ⬝ᵥ y := by
  dsimp [totalLabor, totalProduction, laborPrice]
  rw [Matrix.dotProduct_mulVec t (⅟(leontiefMatrix A)) y]

end Leontief

end LeanPlaneconProject
