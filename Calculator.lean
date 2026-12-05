import LeanPlaneconProject

def getLinha : IO String := do
  (← IO.getStdin).getLine

def trimString (s : String) : String :=
  (s.trimAscii).copy

def aplicarSinal (neg : Bool) (f : Float) : Float :=
  if neg then -f else f

def parseFloat (s : String) : Option Float :=
  let neg := s.startsWith "-"
  let corpo := if s.startsWith "-" || s.startsWith "+" then (s.drop 1).toString else s
  match corpo.splitOn "." with
  | [intPart] =>
      intPart.toNat?.map fun n => aplicarSinal neg (Float.ofNat n)
  | [intPart, fracPart] =>
      match intPart.toNat?, fracPart.toNat? with
      | some n, some d =>
          let fracao := Float.ofNat d / Float.ofNat (10 ^ fracPart.length)
          some (aplicarSinal neg (Float.ofNat n + fracao))
      | _, _ => none
  | _ => none

partial def readFloat (msg : String) : IO Float := do
  IO.println msg
  let line := trimString (← getLinha)
  match parseFloat line with
  | some n => pure n
  | none => do
      IO.println "Número inválido, tente novamente."
      readFloat msg

def leNumero (rotulo : String) : IO Float :=
  readFloat rotulo

def mostrarResultado (op : String) (a b r : Float) : IO Unit :=
  IO.println s!"{a} {op} {b} = {r}"

partial def loop : IO Unit := do
  IO.println "=== Calculadora ==="
  IO.println "1) somar"
  IO.println "2) subtrair"
  IO.println "3) multiplicar"
  IO.println "4) dividir"
  IO.println "0) sair"
  let opcao := trimString (← getLinha)
  match opcao with
  | "0" => IO.println "Tchau!"
  | "1" => do
      let a ← leNumero "Primeiro número:"
      let b ← leNumero "Segundo número:"
      mostrarResultado "+" a b (a + b)
      loop
  | "2" => do
      let a ← leNumero "Primeiro número:"
      let b ← leNumero "Segundo número:"
      mostrarResultado "-" a b (a - b)
      loop
  | "3" => do
      let a ← leNumero "Primeiro número:"
      let b ← leNumero "Segundo número:"
      mostrarResultado "*" a b (a * b)
      loop
  | "4" => do
      let a ← leNumero "Primeiro número:"
      let b ← leNumero "Segundo número:"
      if b == 0 then
        IO.println "Erro: divisão por zero."
      else
        mostrarResultado "/" a b (a / b)
      loop
  | _ => do
      IO.println "Opção inválida."
      loop

def main : IO Unit := loop
