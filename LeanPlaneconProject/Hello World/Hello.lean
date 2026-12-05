-- "Hello World" das provas matemáticas em Lean 4.
--
-- Em Lean, uma proposição é um *tipo*, e provar a proposição é
-- construir um *termo* (um valor) desse tipo. Se o Lean aceita o
-- arquivo sem erro, a prova está correta.

-- 1) A prova mais básica possível: `rfl` (reflexividade).
--    Ela prova igualdades que valem "por definição":
--    `1 + 1` e `2` reduzem para a mesma coisa.
theorem um_mais_um : 1 + 1 = 2 := rfl

-- 2) Mesma ideia, com multiplicação. `3 * 4` também reduz para `12`.
theorem tres_vezes_quatro : 3 * 4 = 12 := rfl

-- 3) Usando um lema já embutido no Lean: comutatividade da adição.
--    `Nat.add_comm a b` é uma prova de `a + b = b + a`.
theorem add_comutativa (a b : Nat) : a + b = b + a := by
  exact Nat.add_comm a b

-- 4) Associatividade da adição, outro lema embutido.
theorem add_associativa (a b c : Nat) : (a + b) + c = a + (b + c) := by
  exact Nat.add_assoc a b c

-- 5) Prova por indução: `0 + n = n`, para todo natural `n`.
--    O caso base (`n = 0`) fecha com `rfl`. No passo (`n+1`),
--    usamos `Nat.add_succ` para reescrever `0 + (n+1)` como
--    `(0 + n) + 1` e então aplicamos a hipótese de indução `ih`.
theorem zero_soma (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Nat.add_succ, ih]
