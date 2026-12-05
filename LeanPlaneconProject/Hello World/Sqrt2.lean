import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

open Nat

/-- Irracionalidade de √2, na forma aritmética.

    Se √2 fosse racional, existiriam `a` e `b` (com `b ≠ 0`) tais que
    `(a/b)² = 2`, ou seja `a² = 2·b²`. Mostramos que isso é impossível.

    A ferramenta é a *valoração 2-ádica* `padicValNat 2 n`: ela conta
    quantas vezes o primo 2 divide `n`. A prova explora o fato de que
    `padicValNat 2 (a²)` é par, enquanto `padicValNat 2 (2·b²)` é ímpar. -/
theorem sqrt2_irracional (a b : ℕ) (hb : b ≠ 0) : a ^ 2 ≠ 2 * b ^ 2 := by
  intro h
  -- Se `a = 0`, então `0 = 2·b²`, o que força `b = 0`, contra `hb`.
  have ha : a ≠ 0 := by
    intro ha0
    have hzero : 2 * b ^ 2 = 0 := by
      rw [ha0] at h
      exact h.symm
    have hb2 : b ^ 2 = 0 := (Nat.mul_eq_zero.mp hzero).resolve_left (by decide : 2 ≠ 0)
    have hb0 : b = 0 := by
      by_contra hb'
      exact (pow_ne_zero 2 hb') hb2
    exact hb hb0
  -- Aplicamos a valoração `padicValNat 2` aos dois lados de `a² = 2·b²`.
  have hval : padicValNat 2 (a ^ 2) = padicValNat 2 (2 * b ^ 2) :=
    congrArg (padicValNat 2) h
  -- Lado esquerdo: `padicValNat 2 (a²) = 2 * padicValNat 2 a` (par).
  have hL : padicValNat 2 (a ^ 2) = 2 * padicValNat 2 a := padicValNat.pow 2 ha
  -- Lado direito: `padicValNat 2 (2·b²) = 1 + 2 * padicValNat 2 b` (ímpar).
  have hR : padicValNat 2 (2 * b ^ 2) = 1 + 2 * padicValNat 2 b := by
    rw [padicValNat.mul (by decide : 2 ≠ 0) (pow_ne_zero 2 hb),
        padicValNat.self (by decide : 1 < 2),
        padicValNat.pow 2 hb]
  -- Combinando: `2·x = 1 + 2·y`, que é par = ímpar, impossível.
  have hcontr : 2 * padicValNat 2 a = 1 + 2 * padicValNat 2 b := by
    rw [← hL, ← hR]
    exact hval
  omega
