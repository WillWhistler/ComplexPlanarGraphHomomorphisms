module

public import SymPlGH.Hardness.Sorted.PumpRatio

/-!
# The factorization `K((i,u),(j,v)) = U_i(u,j) V_j(i,v)`

See Lemma 28.8: the column classes are labelled by `j ∈ [a]` and their
elements by `v ∈ [n]`; the value of `K` at the reference column of
each class and then the ratio to that column give
`K((i,u),(j,v)) = U_i(u,j) V_j(i,v)` with both factors unimodular, and
orthogonality of columns gives `V_j^* V_j = n I`. Columns are kept as
they are; a class is an equivalence class of `∼` (`ratioSetoid`) and `v`
is the column itself.

* `RatioCube`: the classes, `U`, `V`, the factorization and the class
  data (`ClassData`: `n` columns, `V_j^* V_j = V_j V_j^* = n I`, the cube
  eigenvalues `Λ`).
* `exists_ratioCube`: the weighted cube diagonal in every ratio basis
  gives a `RatioCube`.
* `RatioCube.pairing`, `RatioCube.antipode`: the two properties of the row
  ratios used in Thread.
* `colTie`: the column tie `∑_{r,r'} P_0(r,r') w_cd(r) conj w_cd(r') =
  a q [c ∼ d]` (the four-cycle with the chord `P_0`; "Thus both block ties
  are native").
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Hardness.Sorted.Channel

open Matrix Finset
open scoped ComplexConjugate BigOperators

variable {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (lab : ι ≃ Lab k e × Fin a)
  (ρ : Fin e → ℝ) (K : Matrix ι ι ℂ)

/-- **The factorization through the column classes** (Section 28). -/
structure RatioCube where
  /-- The column classes. -/
  J : Type
  [fintypeJ : Fintype J]
  [decEqJ : DecidableEq J]
  /-- The class of a column. -/
  cls : ι → J
  /-- `U_i(u, j)`, indexed by the row `(i, u)`. -/
  U : ι → J → ℂ
  /-- `V_j(i, c)` for a column `c` of the class `j`. -/
  V : J → Lab k e → ι → ℂ
  U_unit : ∀ r j, conj (U r j) * U r j = 1
  fact : ∀ r c, K r c = U r (cls c) * V (cls c) (lab r).1 c
  data : ∀ j, ∃ Λ : ι → ι → ℂ, ClassData ρ (univ.filter fun c => cls c = j) (V j) Λ a

attribute [instance] RatioCube.fintypeJ RatioCube.decEqJ

namespace RatioCube

variable {lab ρ K} (R : RatioCube lab ρ K)

/-- **The ratio pairing in one class** (Lemma 28.9 and the first hypothesis
of Theorem 29.2). -/
theorem pairing (j : R.J) {i₁ i₂ i₃ i₄ : Lab k e} (hne : cubeT ρ i₂ i₁ ≠ cubeT ρ i₄ i₃) :
    ∑ c ∈ univ.filter (fun c => R.cls c = j),
      R.V j i₁ c * conj (R.V j i₂ c) * R.V j i₃ c * conj (R.V j i₄ c) = 0 := by
  obtain ⟨Λ, D⟩ := R.data j
  exact D.pairing hne

/-- **The antipode identity in one class** (Lemma 28.10 and the second
hypothesis of Theorem 29.2). -/
theorem antipode (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1) (j : R.J) :
    ∃ ε : Lab k e → ℂ, (∀ i, conj (ε i) * ε i = 1) ∧ ∃ s : ι → ℂ,
      (∀ c, R.cls c = j → s c = 1 ∨ s c = -1) ∧
      ∀ i c, R.cls c = j → R.V j (anti i) c = ε i * s c * R.V j i c := by
  obtain ⟨Λ, D⟩ := R.data j
  obtain ⟨ε, hε, s, hs, hV⟩ := D.antipode hρ
  exact ⟨ε, hε, s, fun c hc => hs c (by simp [hc]), fun i c hc => hV i c (by simp [hc])⟩

end RatioCube

/-! ### Construction -/

variable {lab ρ K}

/-- The equivalence `∼` of Section 28 as a setoid. -/
def ratioSetoid (hK : K.IsHadamard) : Setoid ι where
  r := Equivalent lab K
  iseqv := ⟨equivalent_refl lab hK, equivalent_symm lab, equivalent_trans lab hK⟩

/-- **The weighted cube gives the factorization** (Lemma 28.8). -/
theorem exists_ratioCube (hK : K.IsHadamard) [Nonempty ι] (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    (hfix : RatioDiagonal (cubeR lab ρ) K) : Nonempty (RatioCube lab ρ K) := by
  classical
  have hρ1 : ∀ t, ρ t ^ 2 ≠ 1 := fun t h => by nlinarith [hρ t]
  obtain ⟨c₀⟩ := ‹Nonempty ι›
  have ha : 0 < a := (lab c₀).2.pos
  have hk : 0 < k := (lab c₀).1.1.pos
  let u₀ : Fin a := ⟨0, ha⟩
  let S := ratioSetoid (lab := lab) hK
  let cls : ι → Quotient S := fun c => Quotient.mk S c
  have hrep : ∀ c, Equivalent lab K c (cls c).out := fun c =>
    equivalent_symm lab (Quotient.mk_out (s := S) c)
  have hcls : ∀ (j : Quotient S) c, cls c = j ↔ Equivalent lab K j.out c := by
    intro j c
    constructor
    · intro h; rw [← h]; exact equivalent_symm lab (hrep c)
    · intro h
      have : cls c = cls j.out := Quotient.sound (equivalent_symm lab h)
      rw [this]; exact Quotient.out_eq j
  let U : ι → Quotient S → ℂ := fun r j => K r j.out
  let V : Quotient S → Lab k e → ι → ℂ := fun j i c => w K c j.out (lab.symm (i, u₀))
  have hU : ∀ r j, conj (U r j) * U r j = 1 := fun r j => (SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular (hK := hK)) r j.out
  have fact : ∀ r c, K r c = U r (cls c) * V (cls c) (lab r).1 c := by
    intro r c
    simp only [U, V]
    rw [hrep c (lab.symm ((lab r).1, u₀)) r (by simp)]
    simp only [w]
    have := (SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular (hK := hK)) r (cls c).out
    linear_combination (-K r c) * this
  -- the ratio vectors inside a class
  have hw : ∀ {c c'}, cls c = cls c' → ∀ r,
      w K c c' r = V (cls c) (lab r).1 c * conj (V (cls c) (lab r).1 c') := by
    intro c c' h r
    simp only [w]
    rw [fact r c, fact r c', ← h, map_mul]
    have := hU r (cls c)
    linear_combination (V (cls c) (lab r).1 c * conj (V (cls c) (lab r).1 c')) * this
  have hcard := card_eq lab
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hq : (Fintype.card ι : ℂ) = ((k * 2 ^ e : ℕ) : ℂ) * a := by rw [hcard]; push_cast; ring
  refine ⟨RatioCube.mk (J := Quotient S) cls U V hU fact (fun j => ?_)⟩
  set C := univ.filter fun c => cls c = j with hC
  have memC : ∀ c, c ∈ C ↔ Equivalent lab K j.out c := fun c => by simp [hC, hcls]
  have sameC : ∀ {c}, c ∈ C → cls c = j := fun h => by simpa [hC] using h
  -- the eigenvalues of the cube on the ratio vectors
  choose Λ hΛ using hfix
  have hn : ((k * 2 ^ e : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hk (pow_pos two_pos e)).ne'
  have ocol : ∀ c ∈ C, ∀ c' ∈ C,
      ∑ i, conj (V j i c) * V j i c' = if c = c' then ((k * 2 ^ e : ℕ) : ℂ) else 0 := by
    intro c hc c' hc'
    have hcc' : cls c = cls c' := (sameC hc).trans (sameC hc').symm
    have hcol := (SymPlGH.Hardness.Sorted.IsHadamard.col_orth (hK := hK)) c c'
    have e1 : ∀ r, conj (K r c) * K r c' = conj (V j (lab r).1 c) * V j (lab r).1 c' := by
      intro r
      rw [fact r c, fact r c', ← hcc', sameC hc, map_mul]
      have := hU r j
      linear_combination (conj (V j (lab r).1 c) * V j (lab r).1 c') * this
    simp_rw [e1] at hcol
    rw [sum_lab lab] at hcol
    have e2 : ∀ i, fiberSum lab (fun r => conj (V j (lab r).1 c) * V j (lab r).1 c') i =
        a * (conj (V j i c) * V j i c') := by
      intro i; simp [fiberSum]
    simp_rw [e2, ← Finset.mul_sum] at hcol
    apply mul_left_cancel₀ haC
    rw [hcol, hq]
    split_ifs <;> ring
  have hCcard : C.card = k * 2 ^ e := by
    rw [← card_equivalent lab ρ hK hρ1 (fun c d => ⟨Λ c d, hΛ c d⟩) j.out]
    congr 1
    ext c; simp [memC]
  have orow : ∀ i i', ∑ c ∈ C, V j i c * conj (V j i' c) =
      if i = i' then ((k * 2 ^ e : ℕ) : ℂ) else 0 := by
    let M : Matrix (Lab k e) C ℂ := Matrix.of fun i c => V j i c
    have hMM : (((k * 2 ^ e : ℕ) : ℂ)⁻¹ • Mᴴ) * M = 1 := by
      ext c c'
      simp only [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        RCLike.star_def, M, smul_eq_mul, Matrix.one_apply, Matrix.of_apply]
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, ocol c c.2 c' c'.2]
      by_cases h : c = c'
      · subst h; simp only [↓reduceIte]; exact inv_mul_cancel₀ hn
      · simp [h, Subtype.ext_iff.not.mp h]
    have eC : C ≃ Lab k e := Fintype.equivOfCardEq (by
      simp [hCcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun])
    have h2 := (Matrix.mul_eq_one_comm_of_equiv eC).mp hMM
    intro i i'
    have := congrFun (congrFun h2 i) i'
    simp only [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.star_def, M, smul_eq_mul, Matrix.one_apply, Matrix.of_apply] at this
    have h3 : ∑ c : C, V j i c * conj (V j i' c) =
        ((k * 2 ^ e : ℕ) : ℂ) * (if i = i' then 1 else 0) := by
      rw [← this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      field_simp
    rw [← Finset.sum_coe_sort C, h3]
    split_ifs <;> simp
  refine ⟨Λ, ⟨hk, ha, fun i c => w_unimodular hK _ _ _, hCcard, ocol, orow, ?_⟩⟩
  intro c hc c' hc' i
  have hcc' : cls c = cls c' := (sameC hc).trans (sameC hc').symm
  have hflat : Equivalent lab K c c' :=
    equivalent_trans lab hK (equivalent_symm lab ((memC c).mp hc)) ((memC c').mp hc')
  have h := congrFun (hΛ c c') (lab.symm (i, u₀))
  rw [cubeR_mulVec, Equiv.apply_symm_apply] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  have hfs : ∀ b, fiberSum lab (w K c c') b = a * (V j b c * conj (V j b c')) := by
    intro b
    have := fiberSum_of_flat lab hflat (lab.symm (b, u₀))
    rw [Equiv.apply_symm_apply] at this
    rw [this, hw hcc', sameC hc, Equiv.apply_symm_apply]
  rw [hw hcc', sameC hc, Equiv.apply_symm_apply] at h
  simp_rw [hfs] at h
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

open scoped Classical in
/-- **The column tie** (Lemma 28.8): the four-cycle through two columns
`c, d` and two rows joined by the chord `P_0`, with opposite signs around
the cycle, has value `∑_{r,r'} P_0(r,r') w_cd(r) conj w_cd(r') = a q [c ∼ d]`
(`P_0 = I_k ⊗ I ⊗ J_a`). -/
theorem colTie (hK : K.IsHadamard) (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    (hfix : RatioDiagonal (cubeR lab ρ) K) (c d : ι) :
    ∑ r, ∑ r', (if (lab r).1 = (lab r').1 then (1 : ℂ) else 0) * w K c d r * conj (w K c d r') =
      if Equivalent lab K c d then (a : ℂ) * Fintype.card ι else 0 := by
  classical
  have hρ1 : ∀ t, ρ t ^ 2 ≠ 1 := fun t h => by nlinarith [hρ t]
  have inner : ∀ r, ∑ r', (if (lab r).1 = (lab r').1 then (1 : ℂ) else 0) * w K c d r *
      conj (w K c d r') = w K c d r * conj (fiberSum lab (w K c d) (lab r).1) := by
    intro r
    rw [sum_lab lab]
    simp only [fiberSum, Equiv.apply_symm_apply, map_sum]
    rw [Finset.sum_eq_single (lab r).1]
    · rw [Finset.mul_sum]; simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  simp_rw [inner]
  rw [sum_lab lab (fun r => w K c d r * conj (fiberSum lab (w K c d) (lab r).1))]
  simp only [fiberSum, Equiv.apply_symm_apply]
  simp_rw [← Finset.sum_mul]
  split_ifs with h
  · have hfs : ∀ i u, ∑ u', w K c d (lab.symm (i, u')) = (a : ℂ) * w K c d (lab.symm (i, u)) := by
      intro i u
      have := fiberSum_of_flat lab h (lab.symm (i, u))
      simpa [fiberSum] using this
    have : ∀ i, (∑ u, w K c d (lab.symm (i, u))) * conj (∑ u, w K c d (lab.symm (i, u))) =
        (a : ℂ) * a := by
      intro i
      rcases isEmpty_or_nonempty (Fin a) with he | ⟨⟨u⟩⟩
      · have : a = 0 := by by_contra hne; exact he.elim ⟨0, Nat.pos_of_ne_zero hne⟩
        subst this; simp
      · rw [hfs i u, map_mul, Complex.conj_natCast]
        have := w_unimodular hK c d (lab.symm (i, u))
        linear_combination (a : ℂ) * a * this
    simp_rw [this]
    rw [Finset.sum_const, Finset.card_univ, card_eq lab]
    simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    ring
  · obtain ⟨μ, hμ⟩ := hfix c d
    have h0 : μ = 0 := by by_contra hμ0; exact h (flat_of_eigen lab ρ hμ0 hμ)
    rw [h0, zero_smul] at hμ
    have hz := fiberSum_eq_zero_of_ker lab ρ hρ1 hμ
    simp only [fiberSum] at hz
    simp [hz]

end SymPlGH.Hardness.Sorted.Channel
