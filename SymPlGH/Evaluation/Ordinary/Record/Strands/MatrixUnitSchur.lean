module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Matrices commuting with the units of a coherent matrix-unit gauge

See Lemma 17.19.

In the coordinates of a coherent matrix-unit gauge a coordinate is a tag, a multiplicity number, a row and a column,
determining it (`hinj`), with every row and column present beside every coordinate (`hrows`, `hcols`); the left and
the right units act on the rows and on the columns (`unitL`, `unitR`), the tags are coordinate projections
(`famProj`). **A matrix commuting with the units and the tags is the identity on the rows and columns times a matrix
on the multiplicity numbers of each tag** (`eq_of_comm_units`). A self-adjoint involution of this kind exchanging the
two multiplicity numbers has one entry in each row (`toggle_unique`); multiplied on the second copy by the conjugate of
that entry (`togglePhase`, `phaseMat`) it becomes the plain toggle (`phaseMat_conj_eq`), while every matrix keeping the
tag and the multiplicity number is kept (`phaseMat_conj_keep`). The phase depends only on the tag
(`togglePhase_eq_of`), and when the matching of partner coordinates (`partnerMat`) carries the involution at one pair
of labels to the transpose of the one at the reversed pair, rephasing both ends keeps it (`phase_partnerMat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open Matrix

variable {ι G' Blk : Type} [Fintype ι] [DecidableEq ι] [DecidableEq G'] [DecidableEq Blk] {B K : ℕ}
  (fam : ι → G') (mult : ι → Fin K) (row col : ι → Fin B) (blkOf : G' → Blk × Blk)

/-- The left unit `E_rs` of a block in gauge coordinates. -/
def unitL (i : Blk) (r s : Fin B) : Matrix ι ι ℂ := Matrix.of fun c' c =>
  if (blkOf (fam c)).1 = i ∧ row c = s ∧ fam c' = fam c ∧ mult c' = mult c ∧ row c' = r ∧ col c' = col c then 1 else 0

/-- The right unit `E_rs` of a block in gauge coordinates. -/
def unitR (i : Blk) (r s : Fin B) : Matrix ι ι ℂ := Matrix.of fun c' c =>
  if (blkOf (fam c)).2 = i ∧ col c = r ∧ fam c' = fam c ∧ mult c' = mult c ∧ row c' = row c ∧ col c' = s then 1 else 0

/-- The projection onto the coordinates of a tag. -/
def famProj (g : G') : Matrix ι ι ℂ := diagonal fun c => if fam c = g then 1 else 0

section Schur

variable {fam mult row col blkOf}
  (hinj : ∀ c c', fam c = fam c' → mult c = mult c' → row c = row c' → col c = col c' → c = c')
  (hrows : ∀ c r, ∃ c', fam c' = fam c ∧ mult c' = mult c ∧ row c' = r ∧ col c' = col c)
  (hcols : ∀ c q, ∃ c', fam c' = fam c ∧ mult c' = mult c ∧ row c' = row c ∧ col c' = q)
  (W : Matrix ι ι ℂ)
  (hL : ∀ i r s, unitL fam mult row col blkOf i r s * W = W * unitL fam mult row col blkOf i r s)
  (hR : ∀ i r s, unitR fam mult row col blkOf i r s * W = W * unitR fam mult row col blkOf i r s)
  (hF : ∀ g, famProj fam g * W = W * famProj fam g)

include hF in
/-- A nonzero entry connects coordinates of the same family. -/
theorem fam_eq_of_ne_zero {c' c : ι} (h : W c' c ≠ 0) : fam c' = fam c := by
  have e := congrFun (congrFun (hF (fam c)) c') c
  simp only [famProj, diagonal_mul, mul_diagonal] at e
  by_contra hne
  have : W c' c = 0 := by simpa [hne] using e.symm
  exact h this

include hinj in
/-- The left unit times a matrix, entrywise. -/
theorem unitL_mul_apply (i : Blk) (r : Fin B) {c' d : ι} (hd : fam d = fam c' ∧ mult d = mult c' ∧ col d = col c')
    (hi : (blkOf (fam c')).1 = i) (c : ι) :
    (unitL fam mult row col blkOf i r (row d) * W) c' c = if row c' = r then W d c else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single d]
  · simp only [unitL, of_apply, hd.1, hi, hd.2.1, hd.2.2, and_true, true_and]
    split_ifs <;> simp
  · intro e _ he
    simp only [unitL, of_apply]
    split_ifs with hh
    · exfalso
      obtain ⟨-, h1, h2, h3, -, h4⟩ := hh
      exact he (hinj e d (h2.symm.trans hd.1.symm) (h3.symm.trans hd.2.1.symm) h1 (h4.symm.trans hd.2.2.symm))
    · simp
  · simp

include hinj in
/-- A matrix times the left unit, entrywise. -/
theorem mul_unitL_apply (i : Blk) (r s : Fin B) (c' : ι) {c e : ι}
    (he : fam e = fam c ∧ mult e = mult c ∧ row e = r ∧ col e = col c) :
    (W * unitL fam mult row col blkOf i r s) c' c = if (blkOf (fam c)).1 = i ∧ row c = s then W c' e else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single e]
  · simp only [unitL, of_apply, he.1, he.2.1, he.2.2.1, he.2.2.2, and_true]
    split_ifs <;> simp
  · intro e' _ he'
    simp only [unitL, of_apply]
    split_ifs with hh
    · exfalso
      obtain ⟨-, -, h2, h3, h4, h5⟩ := hh
      exact he' (hinj e' e (h2.trans he.1.symm) (h3.trans he.2.1.symm) (h4.trans he.2.2.1.symm)
        (h5.trans he.2.2.2.symm))
    · simp
  · simp

include hinj in
/-- The right unit times a matrix, entrywise. -/
theorem unitR_mul_apply (i : Blk) (q : Fin B) {c' d : ι} (hd : fam d = fam c' ∧ mult d = mult c' ∧ row d = row c')
    (hi : (blkOf (fam c')).2 = i) (c : ι) :
    (unitR fam mult row col blkOf i (col d) q * W) c' c = if col c' = q then W d c else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single d]
  · simp only [unitR, of_apply, hd.1, hi, hd.2.1, hd.2.2, true_and]
    split_ifs <;> simp
  · intro e _ he
    simp only [unitR, of_apply]
    split_ifs with hh
    · exfalso
      obtain ⟨-, h1, h2, h3, h4, -⟩ := hh
      exact he (hinj e d (h2.symm.trans hd.1.symm) (h3.symm.trans hd.2.1.symm) (h4.symm.trans hd.2.2.symm) h1)
    · simp
  · simp

include hinj in
/-- A matrix times the right unit, entrywise. -/
theorem mul_unitR_apply (i : Blk) (r q : Fin B) (c' : ι) {c e : ι}
    (he : fam e = fam c ∧ mult e = mult c ∧ row e = row c ∧ col e = q) :
    (W * unitR fam mult row col blkOf i r q) c' c = if (blkOf (fam c)).2 = i ∧ col c = r then W c' e else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single e]
  · simp only [unitR, of_apply, he.1, he.2.1, he.2.2.1, he.2.2.2, and_true]
    split_ifs <;> simp
  · intro e' _ he'
    simp only [unitR, of_apply]
    split_ifs with hh
    · exfalso
      obtain ⟨-, -, h2, h3, h4, h5⟩ := hh
      exact he' (hinj e' e (h2.trans he.1.symm) (h3.trans he.2.1.symm) (h4.trans he.2.2.1.symm)
        (h5.trans he.2.2.2.symm))
    · simp
  · simp

include hinj hrows hL in
/-- A nonzero entry connects coordinates of the same row. -/
theorem row_eq_of_ne_zero {c' c : ι} (h : W c' c ≠ 0) : row c' = row c := by
  have e := congrFun (congrFun (hL (blkOf (fam c')).1 (row c') (row c')) c') c
  rw [unitL_mul_apply hinj W _ _ ⟨rfl, rfl, rfl⟩ rfl] at e
  simp only [ite_true] at e
  obtain ⟨c₁, h1⟩ := hrows c (row c')
  by_contra hne
  have hn : ¬((blkOf (fam c)).1 = (blkOf (fam c')).1 ∧ row c = row c') := fun h' => hne h'.2.symm
  rw [mul_unitL_apply hinj W _ _ _ c' h1] at e
  simp only [hn, ite_false] at e
  exact h e

include hinj hcols hR in
/-- A nonzero entry connects coordinates of the same column. -/
theorem col_eq_of_ne_zero {c' c : ι} (h : W c' c ≠ 0) : col c' = col c := by
  have e := congrFun (congrFun (hR (blkOf (fam c')).2 (col c') (col c')) c') c
  rw [unitR_mul_apply hinj W _ _ ⟨rfl, rfl, rfl⟩ rfl] at e
  simp only [ite_true] at e
  obtain ⟨c₁, h1⟩ := hcols c (col c')
  by_contra hne
  have hn : ¬((blkOf (fam c)).2 = (blkOf (fam c')).2 ∧ col c = col c') := fun h' => hne h'.2.symm
  rw [mul_unitR_apply hinj W _ _ _ c' h1] at e
  simp only [hn, ite_false] at e
  exact h e

include hinj hL in
/-- Moving the rows of an aligned pair of coordinates keeps the entry. -/
theorem apply_row_move {c' c d d' : ι} (hf : fam c' = fam c) (hr : row c' = row c) (r : Fin B)
    (hd : fam d = fam c' ∧ mult d = mult c' ∧ row d = r ∧ col d = col c')
    (hd' : fam d' = fam c ∧ mult d' = mult c ∧ row d' = r ∧ col d' = col c) : W c' c = W d d' := by
  have e := congrFun (congrFun (hL (blkOf (fam d)).1 r (row c')) d) c
  rw [unitL_mul_apply hinj W _ _ ⟨hd.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩ rfl, mul_unitL_apply hinj W _ _ _ d hd'] at e
  have h1 : (blkOf (fam c)).1 = (blkOf (fam d)).1 ∧ row c = row c' := ⟨by rw [hd.1, hf], hr.symm⟩
  simp only [hd.2.2.1, ite_true, h1, and_self] at e
  exact e

include hinj hR in
/-- Moving the columns of an aligned pair of coordinates keeps the entry. -/
theorem apply_col_move {c' c d d' : ι} (hf : fam c' = fam c) (hc : col c' = col c) (q : Fin B)
    (hd : fam d = fam c' ∧ mult d = mult c' ∧ row d = row c' ∧ col d = q)
    (hd' : fam d' = fam c ∧ mult d' = mult c ∧ row d' = row c ∧ col d' = q) : W c' c = W d d' := by
  have e := congrFun (congrFun (hR (blkOf (fam d)).2 (col c') q) d) c
  rw [unitR_mul_apply hinj W _ _ ⟨hd.1.symm, hd.2.1.symm, hd.2.2.1.symm⟩ rfl, mul_unitR_apply hinj W _ _ _ d hd']
    at e
  have h1 : (blkOf (fam c)).2 = (blkOf (fam d)).2 ∧ col c = col c' := ⟨by rw [hd.1, hf], hc.symm⟩
  simp only [hd.2.2.2, ite_true, h1, and_self] at e
  exact e

include hinj hrows hcols hL hR in
/-- **Aligned pairs of coordinates with the same tag and multiplicity numbers have the same entry.** -/
theorem apply_eq_of_aligned {c₁' c₁ c₂' c₂ : ι} (hf₁ : fam c₁' = fam c₁) (hf₂ : fam c₂' = fam c₂)
    (hf : fam c₁ = fam c₂) (hm' : mult c₁' = mult c₂') (hm : mult c₁ = mult c₂) (hr₁ : row c₁' = row c₁)
    (hc₁ : col c₁' = col c₁) (hr₂ : row c₂' = row c₂) (hc₂ : col c₂' = col c₂) : W c₁' c₁ = W c₂' c₂ := by
  obtain ⟨d, hd⟩ := hrows c₁' (row c₂)
  obtain ⟨d', hd'⟩ := hrows c₁ (row c₂)
  have e1 := apply_row_move hinj W hL hf₁ hr₁ (row c₂) hd hd'
  obtain ⟨d₂, hd₂⟩ := hcols d (col c₂)
  obtain ⟨d₂', hd₂'⟩ := hcols d' (col c₂)
  have e2 := apply_col_move hinj W hR (hd.1.trans (hf₁.trans hd'.1.symm)) (hd.2.2.2.trans (hc₁.trans hd'.2.2.2.symm))
    (col c₂) hd₂ hd₂'
  have h1 : d₂ = c₂' := hinj _ _ (hd₂.1.trans (hd.1.trans (hf₁.trans (hf.trans hf₂.symm))))
    (hd₂.2.1.trans (hd.2.1.trans hm')) (hd₂.2.2.1.trans (hd.2.2.1.trans hr₂.symm)) (hd₂.2.2.2.trans hc₂.symm)
  have h2 : d₂' = c₂ := hinj _ _ (hd₂'.1.trans (hd'.1.trans hf)) (hd₂'.2.1.trans (hd'.2.1.trans hm))
    (hd₂'.2.2.1.trans hd'.2.2.1) hd₂'.2.2.2
  rw [e1, e2, h1, h2]

end Schur

/-! ## The phase of a toggle -/

section Toggle

variable {κ : Type} [Fintype κ] [DecidableEq κ] (mk : κ → Fin 2) (Wt : Matrix κ κ ℂ)
  (hW0 : ∀ x y : κ, Wt x y ≠ 0 → (mk x = mk y + 1 ∧ ∀ d : κ, Wt x d ≠ 0 → d = y))
  (hWadj : Wtᴴ = Wt) (hW2 : Wt * Wt = 1)

/-- **The phase of a coordinate under a self-adjoint involution toggling the multiplicity**: the conjugate of the
entry of its row on the second copy, one on the first copy. -/
def togglePhase (c : κ) : ℂ := if mk c = 1 then star (∑ d, Wt c d) else 1

include hW0 in
/-- A row with a single nonzero entry sums to that entry. -/
theorem sum_row_eq {c d : κ} (h : Wt c d ≠ 0) : ∑ e, Wt c e = Wt c d := by
  rw [Finset.sum_eq_single d]
  · intro e _ he
    by_contra hne
    exact he ((hW0 c d h).2 e hne)
  · simp

include hW2 in
/-- Every row has a nonzero entry. -/
theorem exists_ne_zero (c : κ) : ∃ d, Wt c d ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have e := congrFun (congrFun hW2 c) c
  rw [Matrix.mul_apply, one_apply_eq] at e
  simp [h] at e

include hWadj in
/-- The matrix is self-adjoint, entrywise. -/
theorem adj_apply_of (c d : κ) : Wt d c = star (Wt c d) := by
  have := congrFun (congrFun hWadj d) c
  rw [conjTranspose_apply] at this
  exact this.symm

include hW0 hWadj hW2 in
/-- Every nonzero entry has modulus one. -/
theorem star_mul_self_entry {c d : κ} (h : Wt c d ≠ 0) : star (Wt c d) * Wt c d = 1 := by
  have e := congrFun (congrFun hW2 c) c
  rw [Matrix.mul_apply, one_apply_eq, Finset.sum_eq_single d] at e
  · rw [adj_apply_of Wt hWadj c d, mul_comm] at e
    exact e
  · intro e' _ he'
    by_cases h0 : Wt c e' = 0
    · rw [h0, zero_mul]
    · exact absurd ((hW0 c d h).2 e' h0) he'
  · simp

include hW0 hWadj hW2 in
/-- The toggle phases have modulus one. -/
theorem star_togglePhase_mul (c : κ) : star (togglePhase mk Wt c) * togglePhase mk Wt c = 1 := by
  unfold togglePhase
  split_ifs
  · obtain ⟨d, hd⟩ := exists_ne_zero Wt hW2 c
    rw [sum_row_eq mk Wt hW0 hd, star_star, mul_comm]
    exact star_mul_self_entry mk Wt hW0 hWadj hW2 hd
  · simp

include hW0 hWadj hW2 in
/-- **Rephased by its phases the involution is the plain toggle.** -/
theorem togglePhase_conj_apply (c' c : κ) :
    togglePhase mk Wt c' * Wt c' c * star (togglePhase mk Wt c) = if Wt c' c = 0 then 0 else 1 := by
  by_cases h : Wt c' c = 0
  · simp [h]
  · simp only [h, ite_false]
    have hm := (hW0 c' c h).1
    have hc'0 : Wt c c' ≠ 0 := by rw [adj_apply_of Wt hWadj c' c]; exact star_ne_zero.mpr h
    unfold togglePhase
    rcases Fin.exists_fin_two.mp ⟨mk c, rfl⟩ with hc | hc
    · have hc' : mk c' = 1 := by rw [hm, hc]; rfl
      simp only [hc', hc, ite_true, show (0 : Fin 2) ≠ 1 from by decide, ite_false, star_one, mul_one]
      rw [sum_row_eq mk Wt hW0 h]
      exact star_mul_self_entry mk Wt hW0 hWadj hW2 h
    · have hc' : mk c' = 0 := by rw [hm, hc]; rfl
      simp only [hc', hc, ite_true, show (0 : Fin 2) ≠ 1 from by decide, ite_false, one_mul, star_star]
      rw [sum_row_eq mk Wt hW0 hc'0, adj_apply_of Wt hWadj c' c, mul_comm]
      exact star_mul_self_entry mk Wt hW0 hWadj hW2 h

end Toggle

/-! ## The odd generator in the gauge -/

section Gauge

variable {fam : ι → G'} {mult : ι → Fin 2} {row col : ι → Fin B} {blkOf : G' → Blk × Blk}
  (hinj : ∀ c c', fam c = fam c' → mult c = mult c' → row c = row c' → col c = col c' → c = c')
  (hrows : ∀ c r, ∃ c', fam c' = fam c ∧ mult c' = mult c ∧ row c' = r ∧ col c' = col c)
  (hcols : ∀ c q, ∃ c', fam c' = fam c ∧ mult c' = mult c ∧ row c' = row c ∧ col c' = q)
  (W : Matrix ι ι ℂ)
  (hL : ∀ i r s, unitL fam mult row col blkOf i r s * W = W * unitL fam mult row col blkOf i r s)
  (hR : ∀ i r s, unitR fam mult row col blkOf i r s * W = W * unitR fam mult row col blkOf i r s)
  (hF : ∀ g, famProj fam g * W = W * famProj fam g)
  (hP : ∀ k : Fin 2, W * diagonal (fun c => if mult c = k then (1 : ℂ) else 0) =
    diagonal (fun c => if mult c = k + 1 then (1 : ℂ) else 0) * W)
  (hWadj : Wᴴ = W) (hW2 : W * W = 1)

/-- `a + 1 = b + 1` implies `a = b` in `Fin 2`. -/
theorem fin2_add_one_inj {a b : Fin 2} (h : a + 1 = b + 1) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

include hP in
/-- A nonzero entry toggles the multiplicity bit. -/
theorem mult_toggle_of_ne_zero {x y : ι} (h : W x y ≠ 0) : mult x = mult y + 1 := by
  have e := congrFun (congrFun (hP (mult y)) x) y
  simp only [mul_diagonal, diagonal_mul, ite_true, mul_one] at e
  by_contra hne
  simp only [hne, ite_false, zero_mul] at e
  exact h e

include hinj hrows hcols hL hR hF hP in
/-- A nonzero entry toggles the multiplicity bit, and each row has one nonzero entry. -/
theorem toggle_unique : ∀ x y : ι, W x y ≠ 0 → (mult x = mult y + 1 ∧ ∀ d : ι, W x d ≠ 0 → d = y) := by
  intro x y h
  refine ⟨mult_toggle_of_ne_zero W hP h, fun d hd => ?_⟩
  have h1 := mult_toggle_of_ne_zero W hP h
  have h2 := mult_toggle_of_ne_zero W hP hd
  refine hinj d y ((fam_eq_of_ne_zero W hF hd).symm.trans (fam_eq_of_ne_zero W hF h))
    (fin2_add_one_inj (h2.symm.trans h1))
    ((row_eq_of_ne_zero hinj hrows W hL hd).symm.trans (row_eq_of_ne_zero hinj hrows W hL h))
    ((col_eq_of_ne_zero hinj hcols W hR hd).symm.trans (col_eq_of_ne_zero hinj hcols W hR h))

include hinj hrows hcols hL hR hF hP hW2 in
/-- **The phase of a coordinate depends only on its tag and multiplicity number.** -/
theorem togglePhase_eq_of {c c' : ι} (hf : fam c = fam c') (hm : mult c = mult c') :
    togglePhase mult W c = togglePhase mult W c' := by
  unfold togglePhase
  rw [hm]
  split_ifs with h1
  · obtain ⟨d, hd⟩ := exists_ne_zero W hW2 c
    obtain ⟨d', hd'⟩ := exists_ne_zero W hW2 c'
    have hu := toggle_unique hinj hrows hcols W hL hR hF hP
    rw [sum_row_eq mult W hu hd, sum_row_eq mult W hu hd']
    congr 1
    exact apply_eq_of_aligned hinj hrows hcols W hL hR (fam_eq_of_ne_zero W hF hd)
      (fam_eq_of_ne_zero W hF hd') ((fam_eq_of_ne_zero W hF hd).symm.trans (hf.trans (fam_eq_of_ne_zero W hF hd')))
      hm (fin2_add_one_inj ((mult_toggle_of_ne_zero W hP hd).symm.trans (hm.trans (mult_toggle_of_ne_zero W hP hd'))))
      (row_eq_of_ne_zero hinj hrows W hL hd) (col_eq_of_ne_zero hinj hcols W hR hd)
      (row_eq_of_ne_zero hinj hrows W hL hd') (col_eq_of_ne_zero hinj hcols W hR hd')
  · rfl

/-- The diagonal matrix of the phases. -/
abbrev phaseMat : Matrix ι ι ℂ := diagonal (togglePhase mult W)

include hinj hrows hcols hL hR hF hP hWadj hW2 in
/-- The phase matrix is unitary. -/
theorem phaseMat_unitary : (phaseMat (mult := mult) W)ᴴ * phaseMat (mult := mult) W = 1 ∧
    phaseMat (mult := mult) W * (phaseMat (mult := mult) W)ᴴ = 1 := by
  have hu := toggle_unique hinj hrows hcols W hL hR hF hP
  have h := star_togglePhase_mul mult W hu hWadj hW2
  simp only [phaseMat, diagonal_conjTranspose, diagonal_mul_diagonal]
  constructor
  · rw [← diagonal_one]; congr 1; funext c; exact h c
  · rw [← diagonal_one]; congr 1; funext c; rw [Pi.star_apply, mul_comm]; exact h c

include hinj hrows hcols hL hR hF hP hWadj hW2 in
/-- **The rephased odd generator is the plain toggle.** -/
theorem phaseMat_conj_eq : phaseMat (mult := mult) W * W * (phaseMat (mult := mult) W)ᴴ = Matrix.of fun c' c =>
    if fam c' = fam c ∧ mult c' = mult c + 1 ∧ row c' = row c ∧ col c' = col c then 1 else 0 := by
  have hu := toggle_unique hinj hrows hcols W hL hR hF hP
  ext c' c
  simp only [phaseMat, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply, of_apply]
  rw [togglePhase_conj_apply mult W hu hWadj hW2]
  by_cases h : W c' c = 0
  · simp only [h, ite_true]
    symm
    refine ite_eq_right_iff.mpr fun hcond => ?_
    exfalso
    obtain ⟨hf, hm, hr, hc⟩ := hcond
    obtain ⟨d, hd⟩ := exists_ne_zero W hW2 c'
    have hdc : d = c := hinj d c ((fam_eq_of_ne_zero W hF hd).symm.trans hf)
      (fin2_add_one_inj ((mult_toggle_of_ne_zero W hP hd).symm.trans hm))
      ((row_eq_of_ne_zero hinj hrows W hL hd).symm.trans hr) ((col_eq_of_ne_zero hinj hcols W hR hd).symm.trans hc)
    exact hd (hdc ▸ h)
  · simp only [h, ite_false]
    symm
    refine ite_eq_left_iff.mpr fun hn => absurd ⟨fam_eq_of_ne_zero W hF h, mult_toggle_of_ne_zero W hP h,
      row_eq_of_ne_zero hinj hrows W hL h, col_eq_of_ne_zero hinj hcols W hR h⟩ hn

include hinj hrows hcols hL hR hF hP hWadj hW2 in
/-- **Rephasing keeps a matrix that keeps the tag and the multiplicity number.** -/
theorem phaseMat_conj_keep (M : Matrix ι ι ℂ) (hM : ∀ c' c, M c' c ≠ 0 → fam c' = fam c ∧ mult c' = mult c) :
    phaseMat (mult := mult) W * M * (phaseMat (mult := mult) W)ᴴ = M := by
  have hu := toggle_unique hinj hrows hcols W hL hR hF hP
  ext c' c
  simp only [phaseMat, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply]
  by_cases h : M c' c = 0
  · simp [h]
  · obtain ⟨hf, hm⟩ := hM c' c h
    rw [togglePhase_eq_of hinj hrows hcols W hL hR hF hP hW2 hf hm, mul_comm, ← mul_assoc,
      star_togglePhase_mul mult W hu hWadj hW2, one_mul]

end Gauge

/-! ## The cup in the rephased gauge -/

section Cup

variable {κ₁ κ₂ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
  {fam₁ : κ₁ → G'} {mult₁ : κ₁ → Fin 2} {row₁ col₁ : κ₁ → Fin B}
  {fam₂ : κ₂ → G'} {mult₂ : κ₂ → Fin 2} {row₂ col₂ : κ₂ → Fin B} (ιg : G' → G') (hι : Function.Involutive ιg)
  (inj₂ : ∀ c c', fam₂ c = fam₂ c' → mult₂ c = mult₂ c' → row₂ c = row₂ c' → col₂ c = col₂ c' → c = c')
  (W₁ : Matrix κ₁ κ₁ ℂ) (W₂ : Matrix κ₂ κ₂ ℂ)
  (hu₁ : ∀ x y : κ₁, W₁ x y ≠ 0 → (mult₁ x = mult₁ y + 1 ∧ ∀ d : κ₁, W₁ x d ≠ 0 → d = y))
  (hu₂ : ∀ x y : κ₂, W₂ x y ≠ 0 → (mult₂ x = mult₂ y + 1 ∧ ∀ d : κ₂, W₂ x d ≠ 0 → d = y))
  (hal₁ : ∀ x y : κ₁, W₁ x y ≠ 0 → fam₁ x = fam₁ y ∧ row₁ x = row₁ y ∧ col₁ x = col₁ y)
  (hal₂ : ∀ x y : κ₂, W₂ x y ≠ 0 → fam₂ x = fam₂ y ∧ row₂ x = row₂ y ∧ col₂ x = col₂ y)
  (hadj₁ : W₁ᴴ = W₁) (hadj₂ : W₂ᴴ = W₂) (hsq₁ : W₁ * W₁ = 1) (hsq₂ : W₂ * W₂ = 1)

/-- The matching of partner coordinates with exchanged rows and columns. -/
def partnerMat : Matrix κ₁ κ₂ ℂ := Matrix.of fun c' c =>
  if fam₁ c' = ιg (fam₂ c) ∧ mult₁ c' = mult₂ c ∧ row₁ c' = col₂ c ∧ col₁ c' = row₂ c then 1 else 0

end Cup

end SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
