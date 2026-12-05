import LeanPlaneconProject.SeparatingHyperplane
import Mathlib.Topology.Algebra.Module.FiniteDimension

open scoped BigOperators

/-! # Lema de Farkas (a partir do Teorema do Hiperplano Separador)

    Provamos o Lema de Farkas na forma do **cone** (sobre ℝ): para uma matriz
    `A` e um vetor `b`, vale exatamente uma das alternativas:

      (a) `b` é combinação cônica das colunas de `A` (i.e., `∃ x ≥ 0, A x = b`);
      (b) existe `p` com `pᵀA ≤ 0` e `pᵀb > 0`.

    A prova usa o Teorema do Hiperplano Separador (`separating_hyperplane`),
    aplicado ao cone convexo fechado `K = { A x | x ≥ 0 }`. A dificuldade central
    é mostrar que `K` é fechado, via Carathéodory cônico. -/

namespace LeanPlaneconProject

/-- Produto matriz-vetor `A x`, com coordenada `i` igual a `∑ j, A i j * x j`. -/
def matVecMul (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => ∑ j : Fin n, A i j * x j

/-- A `j`-ésima coluna de `A`. -/
def colVec (A : Fin m → Fin n → ℝ) (j : Fin n) : Fin m → ℝ := fun i => A i j

/-- O cone finitamente gerado pelas colunas de `A`: `{ A x | x ≥ 0 }`. -/
def coneOf (A : Fin m → Fin n → ℝ) : Set (Fin m → ℝ) :=
  { y | ∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ y = matVecMul A x }

/-- O suporte de um vetor. -/
noncomputable def support (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j => x j ≠ 0

/-- `matVecMul A` é aditivo. -/
lemma matVecMul_add (A : Fin m → Fin n → ℝ) (x y : Fin n → ℝ) :
    matVecMul A (x + y) = matVecMul A x + matVecMul A y := by
  ext i
  simp only [matVecMul, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  simp only [mul_add]

/-- `matVecMul A` é ℝ-linear (comuta com a ação por escalares). -/
lemma matVecMul_smul (A : Fin m → Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    matVecMul A (c • x) = c • matVecMul A x := by
  ext i
  simp only [matVecMul, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ j : Fin n, A i j * (c * x j)) = ∑ j : Fin n, c * (A i j * x j) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = c * ∑ j : Fin n, A i j * x j := by rw [Finset.mul_sum]

/-- O cone é convexo. -/
lemma coneOf_convex (A : Fin m → Fin n → ℝ) : Convex ℝ (coneOf A) := by
  rintro x hx y hy a b ha hb hab
  rcases hx with ⟨x', hx', rfl⟩
  rcases hy with ⟨y', hy', rfl⟩
  refine ⟨a • x' + b • y', ?_, ?_⟩
  · intro j
    exact add_nonneg (smul_nonneg ha (hx' j)) (smul_nonneg hb (hy' j))
  · rw [matVecMul_add, matVecMul_smul, matVecMul_smul]

/-- O cone é fechado por multiplicação por escalar não-negativo. -/
lemma coneOf_smul_mem (A : Fin m → Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) {y : Fin m → ℝ}
    (hy : y ∈ coneOf A) : t • y ∈ coneOf A := by
  rcases hy with ⟨x, hx, rfl⟩
  refine ⟨t • x, ?_, ?_⟩
  · intro j
    exact smul_nonneg ht (hx j)
  · rw [matVecMul_smul]

/-! ### Passo de troca do Carathéodory cônico -/

/-- Se `h` satisfaz `∑ j, h j • col j = 0` com alguma coordenada negativa no suporte,
    então existe `x' ≥ 0` com `A x' = A x` e suporte estritamente menor. -/
lemma exchange_step (A : Fin m → Fin n → ℝ) {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j)
    (h : Fin n → ℝ) (hh_zero : (∑ j : Fin n, h j • colVec A j) = 0)
    (hh_supp : ∀ j, h j ≠ 0 → x j ≠ 0) (hneg : ∃ j : Fin n, h j < 0) :
    ∃ x' : Fin n → ℝ, (∀ j, 0 ≤ x' j) ∧ matVecMul A x' = matVecMul A x ∧
      (support x').card < (support x).card := by
  classical
  let S : Finset ℝ := (Finset.univ.filter fun j => h j < 0).image (fun j => x j / (-h j))
  have hS : S.Nonempty := by
    rcases hneg with ⟨j, hj⟩
    exact ⟨x j / (-h j), Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩⟩
  let t : ℝ := S.min' hS
  have ht_attain : ∃ j₀ : Fin n, h j₀ < 0 ∧ t = x j₀ / (-h j₀) := by
    rcases Finset.mem_image.mp (Finset.min'_mem S hS) with ⟨j, hjf, hj_eq⟩
    refine ⟨j, (Finset.mem_filter.mp hjf).2, ?_⟩
    dsimp [t]
    exact hj_eq.symm
  have ht_pos : 0 < t := by
    rcases ht_attain with ⟨j₀, hj₀, h⟩
    rw [h]
    exact div_pos (lt_of_le_of_ne (hx j₀) (Ne.symm (hh_supp j₀ (ne_of_lt hj₀))))
      (neg_pos.mpr hj₀)
  have ht_le : ∀ j : Fin n, h j < 0 → t ≤ x j / (-h j) := by
    intro j hj
    exact Finset.min'_le S (x j / (-h j))
      (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩)
  let x' : Fin n → ℝ := x + t • h
  refine ⟨x', ?_, ?_, ?_⟩
  · intro j
    by_cases hhj : h j < 0
    · have hle : t * h j ≥ -x j := by
        have hle' : t * (-h j) ≤ x j := by
          calc t * (-h j) ≤ (x j / (-h j)) * (-h j) :=
              mul_le_mul_of_nonneg_right (ht_le j hhj) (neg_pos.mpr hhj).le
            _ = x j := by exact div_mul_cancel₀ x j (neg_ne_zero.mpr (ne_of_lt hhj))
        nlinarith
      linarith
    · have hx'j : x' j = x j + t * h j := by
        simp [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hx'j]
      exact add_nonneg (hx j) (mul_nonneg ht_pos.le (not_lt.mp hhj))
  · -- matVecMul A x' = matVecMul A x
    have hcoord : matVecMul A h = 0 := by
      ext i
      have := congrArg (fun y : Fin m → ℝ => y i) hh_zero
      simpa [Pi.smul_apply, smul_eq_mul, colVec, matVecMul] using this
    dsimp [x']
    rw [matVecMul_add, matVecMul_smul, hcoord, smul_zero, add_zero]
  · rcases ht_attain with ⟨j₀, hj₀, hj₀eq⟩
    have hx'j₀ : x' j₀ = 0 := by
      simp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hj₀eq]
      field_simp [neg_ne_zero.mpr (ne_of_lt hj₀)]
      ring
    have hx₀ne : x j₀ ≠ 0 := hh_supp j₀ (ne_of_lt hj₀)
    have hsub : support x' ⊆ support x := by
      intro j hj
      rw [support, Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      intro hx0
      have hh0 : h j = 0 := by
        by_contra hhj
        exact hh_supp j hhj hx0
      have hx'j : x' j = x j + t * h j := by
        simp [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hx'j, hx0, hh0, mul_zero, add_zero] at hj
      exact hj rfl
    have hstrict : support x' ⊂ support x := by
      refine ⟨hsub, ?_⟩
      refine ⟨j₀, ?_, ?_⟩
      · rw [support, Finset.mem_filter]
        exact ⟨Finset.mem_univ j₀, hx₀ne⟩
      · rw [support, Finset.mem_filter]
        exact hx'j₀
    exact Finset.card_lt_card hstrict

/-- **Carathéodory cônico**: toda combinação cônica das colunas se escreve com
    suporte linearmente independente. -/
lemma conic_caratheodory (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∃ x' : Fin n → ℝ, (∀ j, 0 ≤ x' j) ∧ matVecMul A x' = matVecMul A x ∧
      LinearIndependent ℝ (fun j : {j : Fin n // x' j ≠ 0} => colVec A j.1) := by
  classical
  have go : ∀ k : ℕ, ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) → (support x).card = k →
      ∃ x' : Fin n → ℝ, (∀ j, 0 ≤ x' j) ∧ matVecMul A x' = matVecMul A x ∧
        LinearIndependent ℝ (fun j : {j : Fin n // x' j ≠ 0} => colVec A j.1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro x hx hk
        by_cases hdep : LinearIndependent ℝ (fun j : {j : Fin n // x j ≠ 0} => colVec A j.1)
        · exact ⟨x, hx, rfl, hdep⟩
        · rw [Fintype.linearIndependent_iff] at hdep
          push_neg at hdep
          rcases hdep with ⟨g, hg_zero, hg_ne⟩
          -- g : {j // x j ≠ 0} → ℝ, ∑ g j • col = 0, g ≠ 0
          let g' : Fin n → ℝ := fun j => if hj : x j ≠ 0 then g ⟨j, hj⟩ else 0
          have hg'_zero : (∑ j : Fin n, g' j • colVec A j) = 0 := by
            rw [Finset.sum_filter]
            simp only [g']
            -- rewrite the filtered sum as a sum over the subtype
            have h : (∑ j in Finset.univ.filter (fun j => x j ≠ 0), g' j • colVec A j)
                = (∑ j : {j : Fin n // x j ≠ 0}, g j • colVec A j.1) := by
              apply Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩)
              · intro j hj; simp [Finset.mem_univ]
              · intro j hj; simp [g', (Finset.mem_filter.mp hj).2]
              · intro a ha b hb h; exact Subtype.ext h
              · intro j hj
                refine ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2⟩, ?_⟩
                ext
                rfl
            rw [h, hg_zero]
          have hg'_supp : ∀ j, g' j ≠ 0 → x j ≠ 0 := by
            intro j hj
            dsimp [g'] at hj
            by_cases hxj : x j ≠ 0
            · exact hxj
            · simp [hxj] at hj
          have hg'_ne : ∃ j : Fin n, g' j ≠ 0 := by
            rcases hg_ne with ⟨j, hj⟩
            exact ⟨j.1, by simpa [g', j.2] using hj⟩
          -- escolher direção h com coordenada negativa
          by_cases hneg : ∃ j : Fin n, g' j < 0
          · rcases exchange_step A hx g' hg'_zero hg'_supp hneg with ⟨x'', hx'', hmul, hless⟩
            rcases ih (support x'').card (by simpa [hk] using hless) x'' hx'' rfl with
              ⟨x''', hx''', hmul', hdep'⟩
            exact ⟨x''', hx''', hmul'.trans hmul, hdep'⟩
          · let g'' : Fin n → ℝ := fun j => -g' j
            have hg''_zero : (∑ j : Fin n, g'' j • colVec A j) = 0 := by
              simpa [g''] using congrArg Neg.neg hg'_zero
            have hg''_supp : ∀ j, g'' j ≠ 0 → x j ≠ 0 := by
              intro j hj; exact hg'_supp j (by simpa [g''] using hj)
            have hg''_neg : ∃ j : Fin n, g'' j < 0 := by
              rcases hg'_ne with ⟨j, hj⟩
              have hgt : 0 < g' j := lt_of_le_of_ne (le_of_not_gt (by intro h; exact hneg ⟨j, h⟩))
                (Ne.symm hj)
              exact ⟨j, by simpa [g'', hgt]⟩
            rcases exchange_step A hx g'' hg''_zero hg''_supp hg''_neg with ⟨x'', hx'', hmul, hless⟩
            rcases ih (support x'').card (by simpa [hk] using hless) x'' hx'' rfl with
              ⟨x''', hx''', hmul', hdep'⟩
            exact ⟨x''', hx''', hmul'.trans hmul, hdep'⟩
  exact go (support x).card x hx rfl

/-! ### Fechamento do cone e Lema de Farkas -/

/-- A restrição de `matVecMul A` ao subespaço gerado por um subconjunto `s` de
    colunas, como aplicação linear. -/
def restrictCols (A : Fin m → Fin n → ℝ) (s : Finset (Fin n)) : (s → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun := fun λ => ∑ j : s, λ j • colVec A j.1
  map_add' := by
    intro x y
    ext i
    simp only [Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul, add_mul, Pi.add_apply]
    ring
  map_smul' := by
    intro c x
    ext i
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.smul_sum]
    ext
    simp only [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]

/-- Se as colunas de `s` são linearmente independentes, `restrictCols A s` é injetiva. -/
lemma restrictCols_ker (A : Fin m → Fin n → ℝ) (s : Finset (Fin n))
    (hind : LinearIndependent ℝ (fun j : s => colVec A j.1)) :
    (restrictCols A s).ker = ⊥ := by
  ext λ
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  constructor
  · intro h
    ext j
    apply (Fintype.linearIndependent_iff.mp hind) (fun j' : s => λ j') ?_ j
    have hλ : (∑ j' : s, λ j' • colVec A j'.1) = 0 := h
    simpa using hλ
  · intro h
    simp [h]

/-- O cone finitamente gerado é a união (finita) dos cones simplíciais independentes. -/
lemma coneOf_eq_union (A : Fin m → Fin n → ℝ) :
    coneOf A = ⋃ s : Finset (Fin n),
      { y | LinearIndependent ℝ (fun j : s => colVec A j.1) ∧
            y ∈ restrictCols A s '' { λ : s → ℝ | ∀ j, 0 ≤ λ j } } := by
  classical
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases conic_caratheodory A x hx with ⟨x', hx', hmul, hind⟩
    let s : Finset (Fin n) := support x'
    refine Set.mem_iUnion.mpr ⟨s, ?_⟩
    refine ⟨?_, ?_⟩
    · have hcomp := hind.comp (fun j : s => (⟨j.1, by
          rw [support, Finset.mem_filter] at j.2
          exact j.2.2⟩ : {j : Fin n // x' j ≠ 0}))
        (by intro a b h; exact Subtype.ext h)
      simpa [Function.comp_def] using hcomp
    · refine ⟨fun j : s => x' j.1, ?_, ?_⟩
      · intro j
        exact hx' j.1
      · rw [← hmul]
        ext i
        simp only [restrictCols, matVecMul]
        rw [Finset.sum_filter]
        rfl
  · rintro ⟨s, hind, λ, hλ, rfl⟩
    refine ⟨fun j => if h : j ∈ s then λ ⟨j, h⟩ else 0, ?_, ?_⟩
    · intro j
      by_cases h : j ∈ s
      · exact hλ ⟨j, h⟩
      · simp [h]
    · ext i
      simp only [restrictCols, matVecMul]
      rw [Finset.sum_filter]
      simp only [Pi.smul_apply, smul_eq_mul, mul_comm]
      congr 1
      apply Finset.sum_attach.symm

/-- O cone finitamente gerado é fechado. -/
lemma isClosed_coneOf (A : Fin m → Fin n → ℝ) : IsClosed (coneOf A) := by
  classical
  rw [coneOf_eq_union]
  refine isClosed_iUnion_of_finite fun s => ?_
  by_cases hind : LinearIndependent ℝ (fun j : s => colVec A j.1)
  · have hset : { y | LinearIndependent ℝ (fun j : s => colVec A j.1) ∧
        y ∈ restrictCols A s '' { λ : s → ℝ | ∀ j, 0 ≤ λ j } }
      = restrictCols A s '' { λ : s → ℝ | ∀ j, 0 ≤ λ j } := by
      ext y; simp [hind]
    rw [hset]
    have hker := restrictCols_ker A s hind
    have hclosedemb := LinearMap.isClosedEmbedding_of_injective hker
    have horth : IsClosed ({ λ : s → ℝ | ∀ j, 0 ≤ λ j } : Set (s → ℝ)) := by
      rw [Set.setOf_forall]
      refine isClosed_biInter fun j _ => ?_
      exact isClosed_Ici.preimage (continuous_apply j)
    exact hclosedemb.isClosedMap horth
  · have hset : { y | LinearIndependent ℝ (fun j : s => colVec A j.1) ∧
        y ∈ restrictCols A s '' { λ : s → ℝ | ∀ j, 0 ≤ λ j } } = ∅ := by
      ext y; simp [hind]
    rw [hset]
    exact isClosed_empty

/-- **Lema de Farkas** (forma do cone, sobre ℝ). -/
theorem farkas_cone (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    (∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ matVecMul A x = b) ∨
    (∃ p : Fin m → ℝ, (∀ j, ∑ i : Fin m, p i * A i j ≤ 0) ∧ (0 < ∑ i : Fin m, p i * b i)) := by
  classical
  by_cases hb : b ∈ coneOf A
  · left
    rcases hb with ⟨x, hx, hbx⟩
    exact ⟨x, hx, hbx.symm⟩
  · right
    obtain ⟨p, α, hp_le, hα_lt⟩ :=
      separating_hyperplane m (coneOf A) (coneOf_convex A) (isClosed_coneOf A) hb
    refine ⟨p, ?_, ?_⟩
    · intro j
      -- pᵀA_j ≤ 0 via o argumento de escala (cone fechado sob smul)
      by_contra hpos
      have hpos' : 0 < ∑ i : Fin m, p i * A i j := lt_of_not_ge hpos
      -- coluna j pertence ao cone
      have hcol : (fun i => A i j) ∈ coneOf A := by
        refine ⟨fun j' => if j' = j then 1 else 0, ?_, ?_⟩
        · intro j'; simp
        · ext i; simp [matVecMul, Finset.sum_ite_eq, mul_comm]
      -- para n grande, (n : ℝ) • col está no cone, contradizendo a separação
      obtain ⟨k, hk⟩ := exists_nat_gt ((α + 1) / (∑ i : Fin m, p i * A i j))
      have hscaled : ((k : ℝ) • (fun i => A i j)) ∈ coneOf A := by
        exact coneOf_smul_mem A (by positivity : (0 : ℝ) ≤ k) hcol
      have hbound : (∑ i : Fin m, p i * ((k : ℝ) * A i j)) ≤ α := hp_le ((k : ℝ) • (fun i => A i j)) hscaled
      have hsum : (∑ i : Fin m, p i * ((k : ℝ) * A i j)) = (k : ℝ) * (∑ i : Fin m, p i * A i j) := by
        rw [Finset.mul_sum]
        simp [mul_assoc, mul_comm, mul_left_comm]
      rw [hsum] at hbound
      have hk' : α + 1 < (k : ℝ) * (∑ i : Fin m, p i * A i j) := by
        have : (α + 1) / (∑ i : Fin m, p i * A i j) < (k : ℝ) := hk
        exact (lt_div_iff₀ hpos').mp this
      linarith
    · -- 0 < pᵀb
      have hzero : 0 ≤ α := by
        have h0 : (0 : Fin m → ℝ) ∈ coneOf A := by
          refine ⟨0, by intro j; simp, ?_⟩
          ext i; simp [matVecMul]
        have hb0 := hp_le (0 : Fin m → ℝ) h0
        simpa using hb0
      linarith

end LeanPlaneconProject
