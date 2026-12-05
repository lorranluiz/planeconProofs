import LeanPlaneconProject.LeontiefModel
import Mathlib.Tactic
import Mathlib.Topology.Order.MonotoneConvergence

open scoped BigOperators Matrix
open Filter

/-! # Fechamento dinâmico — gap reprodutivo e dinâmica de H (Artigo 1, II.E e III.F)

    Formaliza a **parte dinâmica** adiada do artigo *Planificação Econômica
    Direta* (HTML):

    * `reproductiveGap`: `e(H,L,J) = H − L·J` (Eq. 12);
    * `reproductiveGap_self`: a identidade estática `e(H,L,H/L) = 0` (Eq. 3→12);
    * `reproductiveGap_eq_zero_iff`: a leitura de viabilidade `e = 0 ⟺ H = L·J`;
    * `Nonincreasing` + `gap_nonincreasing`: a dinâmica monotônica
      `H(t+1) ≤ H(t)` (Eq. 14) e o gap não-crescente correspondente;
    * `gap_minimized_at_ratio`: o alvo de controle — `J = H/L` minimiza `|e|`
      (a zero);
    * `gap_minimized_constrained`: a versão restrita — o minimizador de
      `|H − L·J|` sobre `J ∈ [J_min, J_max]` é a projeção de `H/L` no intervalo;
    * `reproductiveGap_self_leontief`: conexão com `H = tᵀ(I−A)⁻¹y`.

    A convergência do Artigo 2 (`λ̄→1 ⟹ ∇L→0`) fica adiada (exige sequências com
    limites ou a definição de um algoritmo iterativo). -/

namespace LeanPlaneconProject

namespace DynamicClosure

open Leontief

noncomputable section

/-! ## O gap reprodutivo (Eq. 12) -/

/-- **Gap reprodutivo**: `e = H − L·J`, a diferença entre o esforço socialmente
    necessário `H` e o trabalho disponível `L·J` (Eq. 12). -/
def reproductiveGap (H L J : ℝ) : ℝ :=
  H - L * J

/-- Reescreve o gap como `L·(H/L − J)` (para `L ≠ 0`). -/
lemma reproductiveGap_mul (H L J : ℝ) (hL : L ≠ 0) :
    reproductiveGap H L J = L * (H / L - J) := by
  dsimp [reproductiveGap]
  rw [mul_sub, mul_div_cancel₀ _ hL]

/-- **Identidade estática** (Eq. 3→12): com `J = H/L`, o gap é nulo. No plano
    estático, `e = 0` é identidade, pois `J* := Hlim/L` é definido como quociente. -/
lemma reproductiveGap_self (H L : ℝ) (hL : L ≠ 0) :
    reproductiveGap H L (H / L) = 0 := by
  dsimp [reproductiveGap]
  rw [mul_div_cancel₀ _ hL, sub_self]

/-- **Leitura de viabilidade**: `e = 0 ⟺ H = L·J`. -/
lemma reproductiveGap_eq_zero_iff (H L J : ℝ) :
    reproductiveGap H L J = 0 ↔ H = L * J := by
  dsimp [reproductiveGap]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    ring

/-! ## A dinâmica monotônica de H (Eq. 14) -/

/-- `H` é **não-crescente**: `H(t+1) ≤ H(t)` (Eq. 14). -/
def Nonincreasing (H : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, H (t + 1) ≤ H t

/-- Se `H` é não-crescente (e `L`, `J` são fixos), o gap `e(t) = H(t) − L·J`
    também é não-crescente. -/
lemma gap_nonincreasing (H : ℕ → ℝ) (L J : ℝ) (h : Nonincreasing H) :
    ∀ t : ℕ, reproductiveGap (H (t + 1)) L J ≤ reproductiveGap (H t) L J := by
  intro t
  dsimp [reproductiveGap]
  exact sub_le_sub_right (h t) (L * J)

/-! ## O alvo de controle (Eq. 13) -/

/-- **Controle irrestrito**: `J = H/L` minimiza `|e|` (a zero). -/
lemma gap_minimized_at_ratio (H L : ℝ) (hL : L ≠ 0) :
    ∀ J : ℝ, |reproductiveGap H L (H / L)| ≤ |reproductiveGap H L J| := by
  intro J
  rw [reproductiveGap_self H L hL, abs_zero]
  exact abs_nonneg (reproductiveGap H L J)

/-- A distância `|c − J|` é minimizada sobre `J ∈ [a, b]` pelo ponto do intervalo
    mais próximo de `c`, isto é, `min b (max a c)` (a projeção de `c` no
    intervalo `[a,b]`). -/
lemma abs_clamp_sub_le (c a b : ℝ) (hab : a ≤ b) :
    ∀ J : ℝ, a ≤ J → J ≤ b → |c - min b (max a c)| ≤ |c - J| := by
  by_cases hca : c ≤ a
  · intro J haJ _hJb
    have hclamp : min b (max a c) = a := by
      rw [max_eq_left hca, min_eq_right hab]
    rw [hclamp]
    have hca' : c - a ≤ 0 := sub_nonpos.mpr hca
    have hcJ : c - J ≤ 0 := sub_nonpos.mpr (le_trans hca haJ)
    rw [abs_of_nonpos hca', abs_of_nonpos hcJ]
    linarith
  · by_cases hbc : b ≤ c
    · intro J _haJ hJb
      have hclamp : min b (max a c) = b := by
        rw [max_eq_right (le_of_lt (lt_of_not_ge hca)), min_eq_left hbc]
      rw [hclamp]
      have hcb : 0 ≤ c - b := sub_nonneg.mpr hbc
      have hcJ : 0 ≤ c - J := sub_nonneg.mpr (le_trans hJb hbc)
      rw [abs_of_nonneg hcb, abs_of_nonneg hcJ]
      exact sub_le_sub_left hJb c
    · intro J _haJ _hJb
      have hclamp : min b (max a c) = c := by
        rw [max_eq_right (le_of_lt (lt_of_not_ge hca)),
          min_eq_right (le_of_lt (lt_of_not_ge hbc))]
      rw [hclamp, sub_self, abs_zero]
      exact abs_nonneg (c - J)

/-- **Controle restrito** (Eq. 13): o minimizador de `|H − L·J|` sobre
    `J ∈ [J_min, J_max]` (com `L > 0` e `J_min ≤ J_max`) é a projeção de `H/L`
    no intervalo, `J = min J_max (max J_min (H/L))`. -/
theorem gap_minimized_constrained (H L J_min J_max : ℝ) (hL : 0 < L)
    (hmm : J_min ≤ J_max) :
    ∀ J : ℝ, J_min ≤ J → J ≤ J_max →
      |reproductiveGap H L (min J_max (max J_min (H / L)))| ≤ |reproductiveGap H L J| := by
  intro J hJmin hJmax
  have habs : |H / L - min J_max (max J_min (H / L))| ≤ |H / L - J| :=
    abs_clamp_sub_le (H / L) J_min J_max hmm J hJmin hJmax
  have habsl : |reproductiveGap H L (min J_max (max J_min (H / L)))|
      = L * |H / L - min J_max (max J_min (H / L))| := by
    rw [reproductiveGap_mul H L _ (ne_of_gt hL), abs_mul, abs_of_nonneg hL.le]
  have habsr : |reproductiveGap H L J| = L * |H / L - J| := by
    rw [reproductiveGap_mul H L J (ne_of_gt hL), abs_mul, abs_of_nonneg hL.le]
  rw [habsl, habsr]
  exact mul_le_mul_of_nonneg_left habs hL.le

/-! ## Conexão com o modelo de Leontief -/

/-- A identidade estática aplicada ao esforço de Leontief:
    `e(tᵀ(I−A)⁻¹y, L, tᵀ(I−A)⁻¹y/L) = 0`. -/
lemma reproductiveGap_self_leontief {n : ℕ} (t : Fin n → ℝ)
    (a : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (L : ℝ)
    [Invertible (leontiefMatrix a)] (hL : L ≠ 0) :
    reproductiveGap (totalLabor t a y) L (totalLabor t a y / L) = 0 :=
  reproductiveGap_self (totalLabor t a y) L hL

/-! ## Convergência a partir da dinâmica monotônica (Eq. 14) -/

/-- A **dinâmica monotônica** da máquina de estados (Eq. 14): `H` é não-crescente
    (`H(t+1) ≤ H(t)`) e sempre positivo (`H(t) > 0`). -/
def MonotoneDynamics (H : ℕ → ℝ) : Prop :=
  Antitone H ∧ (∀ t, 0 < H t)

/-- `Nonincreasing` (a forma da Eq. 14) implica `Antitone`. -/
lemma antitone_of_nonincreasing {H : ℕ → ℝ} (h : Nonincreasing H) : Antitone H :=
  antitone_nat_of_succ_le h

/-- **Convergência monotônica**: uma sequência não-crescente e limitada por baixo
    (por `0`) converge. -/
theorem monotone_convergence (H : ℕ → ℝ) (h : MonotoneDynamics H) :
    ∃ Hlim : ℝ, Tendsto H atTop (nhds Hlim) := by
  rcases h with ⟨hanti, hpos⟩
  rcases tendsto_atTop_of_antitone hanti with hbot | ⟨l, hl⟩
  · exfalso
    have hle : ∀ᶠ t in atTop, H t ≤ (-1 : ℝ) := (tendsto_atBot.mp hbot) (-1)
    have hgt : ∀ᶠ t in atTop, (-1 : ℝ) < H t :=
      Eventually.of_forall (fun t => lt_trans (by norm_num : (-1 : ℝ) < 0) (hpos t))
    rcases (hle.and hgt).exists with ⟨t, hle_t, hgt_t⟩
    exact (not_lt_of_ge hle_t) hgt_t
  · exact ⟨l, hl⟩

/-- **Convergência do gap**: se `H(t) → Hlim`, o gap `e(t) = H(t) − L·J` converge a
    `e(Hlim,L,J) = Hlim − L·J`. -/
theorem gap_convergence (H : ℕ → ℝ) (L J Hlim : ℝ) (hH : Tendsto H atTop (nhds Hlim)) :
    Tendsto (fun t : ℕ => reproductiveGap (H t) L J) atTop (nhds (reproductiveGap Hlim L J)) := by
  dsimp [reproductiveGap]
  exact hH.sub (tendsto_const_nhds (x := L * J))

/-- **Gap tende a zero sob escolha informada de `J`**: se `J = Hlim/L` (o teto
    endógeno no limite), então `e(t) → 0`. -/
theorem gap_tendsto_zero_of_informed (H : ℕ → ℝ) (L Hlim : ℝ) (hH : Tendsto H atTop (nhds Hlim))
    (hL : L ≠ 0) :
    Tendsto (fun t : ℕ => reproductiveGap (H t) L (Hlim / L)) atTop (nhds 0) := by
  have h0 : reproductiveGap Hlim L (Hlim / L) = 0 := reproductiveGap_self Hlim L hL
  simpa [h0] using (gap_convergence H L (Hlim / L) Hlim hH)

end

end DynamicClosure

end LeanPlaneconProject
