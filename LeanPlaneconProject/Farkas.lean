import EconCSLib.Math.LinearAlgebra.Farkas

open Finset BigOperators
open EconCSLib.LinearAlgebra

/-! # Exemplo do Lema de Farkas (EconCSLib)

    Demonstração mínima do uso do `farkas_lemma` da EconCSLib sobre `ℚ`.

    Sistema (1 variável, 1 restrição): `x ≥ 1`, ou seja `A = [1]`, `b = [1]`.
    Objetivo: `2·x`, com cota `d = 2`.

    O "certificado dual" é `u = 2`: como `u·A = 2 = c` e `u·b = 2 ≥ 2 = d`,
    o Lema de Farkas (direção ←: certificado ⇒ cota primal) conclui que
    `2 ≤ 2·x` para todo `x` viável. Sem a EconCSLib, a prova dessa direção
    exige o argumento de soma ponderada + o Teorema da Alternativa. -/

example (x : ℚ) (hx : 1 ≤ x) : 2 ≤ 2 * x := by
  let A : Fin 1 → Fin 1 → ℚ := fun _ _ => 1
  let b : Fin 1 → ℚ := fun _ => 1
  let c : Fin 1 → ℚ := fun _ => 2
  let u : Fin 1 → ℚ := fun _ => 2
  -- Certificado dual: u ≥ 0, uᵀA = c, e ⟨u, b⟩ ≥ d.
  have hu_nn : ∀ i : Fin 1, 0 ≤ u i := by intro i; norm_num [u]
  have hu_eq : ∀ j : Fin 1, (∑ i : Fin 1, u i * A i j) = c j := by
    intro j; norm_num [u, A, c]
  have hu_b : (2 : ℚ) ≤ ∑ i : Fin 1, u i * b i := by norm_num [u, b]
  -- O sistema `x ≥ 1` é viável (por exemplo, x = 1).
  have hfeas : IsFeasible A b := by
    refine ⟨fun _ => (1 : ℚ), ?_⟩
    intro i; norm_num [b, A, rowEval]
  -- Aplica o Lema de Farkas (direção ←).
  have hF := (farkas_lemma A b c (2 : ℚ) hfeas).2 ⟨u, hu_nn, hu_eq, hu_b⟩
  -- Instancia a cota primal no nosso `x` viável.
  have hx' : ∀ i : Fin 1, b i ≤ ∑ j : Fin 1, A i j * (fun _ => x) j := by
    intro i; norm_num [b, A, hx]
  simpa [c] using hF (fun _ => x) hx'
