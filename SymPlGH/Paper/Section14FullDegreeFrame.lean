module

public import SymPlGH.Decision.Primary.Datum
public import SymPlGH.Decision.ReplicaDatum.Gadget
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryRays
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductShiftReverse
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductWordWitness
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductGauge
public import SymPlGH.Problem.RouteSAssembly
public import SymPlGH.Problem.Cyclic.CyclicFramedPresentation
public import SymPlGH.Even.Direct.Even.EvenRouteEntrance

/-!
# The frame of a weighted Hadamard matrix at the degrees modulo its period (Section 14)

A weighted Hadamard matrix `W` of period `p` has, for each side and each degree class `r` modulo `p`, its
weights at the degree `r` (Section 10, weighted Hadamard matrices). An even datum with a framed cyclic
presentation `C` of entry period `p` presents `W` through its local palette, whose grades are taken modulo the
divisor `g = gcd(ord, p)` of `p`; a weight of grade `ρ` modulo `g` is a weight at every degree `r` modulo `p` with
`r ≡ ρ` modulo `g`.

`fullDegreeFrame C` is the frame with these weights put at their degrees modulo `p`: its base presentation has the
matrix of the datum and one label for each degree `r` modulo `p` and each field of the datum at a grade
congruent to `r` modulo `g` (`fullBase`, `fullPalette`), and it is the trivial frame on it (unit gauges, framed
orders `p`). It has the same matrix (`fullDegreeFrame_block`), every weight of the datum at every permitted degree
(`fullDegreeFrame_leftLabel`, `fullDegreeFrame_rightLabel`), every field of it a product of fields of the datum
whose grades add up to its degree modulo `g` (`fullDegreeFrame_leftWord`, `fullDegreeFrame_rightWord`); it is even
at `p` (`isEvenDatum_fullDegreeFrame`), has a cyclic presentation at the entry period `p`
(`exists_fullDegreeCyclic`), and every cyclic presentation of it has finite raw type when `C` has
(`hasFiniteRawType_fullDegree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.FullDegree

open SymPlGH SymPlGH.TwoSorted SymPlGH.Decision.Primary SymPlGH.Decision.ReplicaDatum
open scoped Classical

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {p : ℕ}

local notation "Loc" => FramedCyclicPresentation.localPalette D p

/-- The left weights of the datum at the degree `r` modulo `p`: the left fields of a grade congruent to `r`
modulo the local order. -/
def leftFamilies (D : FramedProductData P₀ R₀) (p : ℕ) : Fin p → Finset (Fin q → D.presentation.field.K) :=
  fun r => (Finset.univ.filter fun m : Fin D.presentation.leftFields.length =>
    r.val % (FramedCyclicPresentation.localPalette D p).leftOrder =
      (FramedCyclicPresentation.localPalette D p).left_grade m).image D.presentation.leftFields.get

/-- The right weights of the datum at the degree `r` modulo `p`. -/
def rightFamilies (D : FramedProductData P₀ R₀) (p : ℕ) : Fin p → Finset (Fin q → D.presentation.field.K) :=
  fun r => (Finset.univ.filter fun m : Fin D.presentation.rightFields.length =>
    r.val % (FramedCyclicPresentation.localPalette D p).rightOrder =
      (FramedCyclicPresentation.localPalette D p).right_grade m).image D.presentation.rightFields.get

/-- **The base presentation at the full degrees**: the matrix of the datum, and one label for each degree `r`
modulo `p` and each weight at `r`. -/
def fullBase (D : FramedProductData P₀ R₀) (p : ℕ) : Presentation q q :=
  { D.presentation with
    leftFields := framedTableFieldList (leftFamilies D p)
    rightFields := framedTableFieldList (rightFamilies D p) }

/-- The palette of the base presentation: the degrees modulo `p`. -/
def fullPalette (D : FramedProductData P₀ R₀) (p : ℕ) (hp : 0 < p) : ResiduePalette (fullBase D p) where
  leftOrder := p
  rightOrder := p
  leftPositive := hp
  rightPositive := hp
  left_grade μ := (framedTableFieldGrade (leftFamilies D p) μ).val
  right_grade μ := (framedTableFieldGrade (rightFamilies D p) μ).val
  leftGrade_lt μ := (framedTableFieldGrade (leftFamilies D p) μ).isLt
  rightGrade_lt μ := (framedTableFieldGrade (rightFamilies D p) μ).isLt

theorem exists_leftOrigin (μ : Fin (fullBase D p).leftFields.length) :
    ∃ m : Fin D.presentation.leftFields.length,
      (framedTableFieldGrade (leftFamilies D p) μ).val % (Loc).leftOrder = (Loc).left_grade m ∧
      D.presentation.leftFields.get m = (fullBase D p).leftFields.get μ := by
  have h := framedTableField_grade_mem (leftFamilies D p) μ
  simp only [leftFamilies, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨m, hm, he⟩ := h
  exact ⟨m, hm, he⟩

theorem exists_rightOrigin (μ : Fin (fullBase D p).rightFields.length) :
    ∃ m : Fin D.presentation.rightFields.length,
      (framedTableFieldGrade (rightFamilies D p) μ).val % (Loc).rightOrder = (Loc).right_grade m ∧
      D.presentation.rightFields.get m = (fullBase D p).rightFields.get μ := by
  have h := framedTableField_grade_mem (rightFamilies D p) μ
  simp only [rightFamilies, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨m, hm, he⟩ := h
  exact ⟨m, hm, he⟩

/-- The weight of the datum carried by a left label of the base presentation. -/
def leftOrigin (μ : Fin (fullBase D p).leftFields.length) : Fin D.presentation.leftFields.length :=
  Classical.choose (exists_leftOrigin μ)

/-- The weight of the datum carried by a right label of the base presentation. -/
def rightOrigin (μ : Fin (fullBase D p).rightFields.length) : Fin D.presentation.rightFields.length :=
  Classical.choose (exists_rightOrigin μ)

theorem leftOrigin_spec (μ : Fin (fullBase D p).leftFields.length) :
    (framedTableFieldGrade (leftFamilies D p) μ).val % (Loc).leftOrder = (Loc).left_grade (leftOrigin μ) ∧
      D.presentation.leftFields.get (leftOrigin μ) = (fullBase D p).leftFields.get μ :=
  Classical.choose_spec (exists_leftOrigin μ)

theorem rightOrigin_spec (μ : Fin (fullBase D p).rightFields.length) :
    (framedTableFieldGrade (rightFamilies D p) μ).val % (Loc).rightOrder = (Loc).right_grade (rightOrigin μ) ∧
      D.presentation.rightFields.get (rightOrigin μ) = (fullBase D p).rightFields.get μ :=
  Classical.choose_spec (exists_rightOrigin μ)

theorem gradedProductTable_leftOrigin (word : List (Fin (fullBase D p).leftFields.length)) (x : Fin q) :
    gradedProductTable D.presentation.leftFields (word.map leftOrigin) x =
      gradedProductTable (fullBase D p).leftFields word x := by
  rw [gradedProductTable_apply, gradedProductTable_apply, List.map_map]
  congr 1
  exact List.map_congr_left fun μ _ => congrFun (leftOrigin_spec μ).2 x

theorem gradedProductTable_rightOrigin (word : List (Fin (fullBase D p).rightFields.length)) (y : Fin q) :
    gradedProductTable D.presentation.rightFields (word.map rightOrigin) y =
      gradedProductTable (fullBase D p).rightFields word y := by
  rw [gradedProductTable_apply, gradedProductTable_apply, List.map_map]
  congr 1
  exact List.map_congr_left fun μ _ => congrFun (rightOrigin_spec μ).2 y

/-! ### Finite raw type passes to the base presentation -/

section Rays

variable {n : ℕ} {word : Fin n → Bool}

theorem local_leftOrder_dvd : (Loc).leftOrder ∣ p := Nat.gcd_dvd_right _ _
theorem local_rightOrder_dvd : (Loc).rightOrder ∣ p := Nat.gcd_dvd_right _ _

/-- A gadget of the base presentation read in the datum: every label replaced by the weight it carries. -/
def originGadget (hp : 0 < p) (H : ResidueBoundaryGadget (fullPalette D p hp) word) :
    ResidueBoundaryGadget (Loc) word :=
  carry H (fun v => (H.input.leftMarks v).map leftOrigin) (fun w => (H.input.rightMarks w).map rightOrigin)
    ⟨fun v off => by
      have h := gradeLaw_of_dvd (fullPalette D p hp).left_grade (H.input.leftMarks v) (local_leftOrder_dvd (D := D) (p := p)) _
        (H.legal.1 v off)
      change (((H.input.leftMarks v).map leftOrigin).map (Loc).left_grade).sum % (Loc).leftOrder = _
      rw [List.map_map]
      refine Eq.trans ?_ h
      congr 2
      exact List.map_congr_left fun μ _ => (leftOrigin_spec μ).1.symm,
     fun w off => by
      have h := gradeLaw_of_dvd (fullPalette D p hp).right_grade (H.input.rightMarks w) (local_rightOrder_dvd (D := D) (p := p)) _
        (H.legal.2 w off)
      change (((H.input.rightMarks w).map rightOrigin).map (Loc).right_grade).sum % (Loc).rightOrder = _
      rw [List.map_map]
      refine Eq.trans ?_ h
      congr 2
      exact List.map_congr_left fun μ _ => (rightOrigin_spec μ).1.symm⟩

theorem tensor_originGadget (hp : 0 < p) (H : ResidueBoundaryGadget (fullPalette D p hp) word) :
    (originGadget hp H).tensor = H.tensor := by
  funext c
  rw [ResidueBoundaryGadget.tensor_eq_weightedRead, ResidueBoundaryGadget.tensor_eq_weightedRead]
  have hl : (fun v => gradedProductTable D.presentation.leftFields ((originGadget hp H).input.leftMarks v)) =
      fun v => gradedProductTable (fullBase D p).leftFields (H.input.leftMarks v) :=
    funext fun v => funext fun x => gradedProductTable_leftOrigin _ x
  have hr : (fun w => gradedProductTable D.presentation.rightFields ((originGadget hp H).input.rightMarks w)) =
      fun w => gradedProductTable (fullBase D p).rightFields (H.input.rightMarks w) :=
    funext fun w => funext fun y => gradedProductTable_rightOrigin _ y
  rw [hl, hr]
  rfl

theorem originGadget_unmarked (hp : 0 < p) {H : ResidueBoundaryGadget (fullPalette D p hp) word}
    (hH : H.UnmarkedTerminals) : (originGadget hp H).UnmarkedTerminals :=
  ⟨fun v hv => by
      change (H.input.leftMarks v).map leftOrigin = []
      rw [hH.1 v hv, List.map_nil],
   fun w hw => by
      change (H.input.rightMarks w).map rightOrigin = []
      rw [hH.2 w hw, List.map_nil]⟩

/-- **Finitely many unmarked lines of the datum give finitely many unmarked lines of the base presentation.** -/
theorem finite_unmarkedRays_fullPalette (hp : 0 < p)
    (finite : (ResidueBoundaryGadget.unmarkedRays (Loc) word).Finite) :
    (ResidueBoundaryGadget.unmarkedRays (fullPalette D p hp) word).Finite := by
  refine finite.subset ?_
  rintro _ ⟨T, ⟨H, unm, live, rfl⟩, rfl⟩
  exact ⟨H.tensor, ⟨originGadget hp H, originGadget_unmarked hp unm,
    by rw [tensor_originGadget]; exact live, tensor_originGadget hp H⟩, rfl⟩

end Rays

/-! ### The trivial frame on the base presentation -/

variable (C : FramedCyclicPresentation D p)

theorem fullBase_leftRoots (μ : Fin (fullBase D p).leftFields.length) (x : Fin q) :
    (fullBase D p).leftFields.get μ x = 0 ∨ (fullBase D p).leftFields.get μ x ^ C.tagPeriod = 1 := by
  rw [← (leftOrigin_spec μ).2]
  exact C.leftRoots _ x

theorem fullBase_rightRoots (μ : Fin (fullBase D p).rightFields.length) (y : Fin q) :
    (fullBase D p).rightFields.get μ y = 0 ∨ (fullBase D p).rightFields.get μ y ^ C.tagPeriod = 1 := by
  rw [← (rightOrigin_spec μ).2]
  exact C.rightRoots _ y

/-- **The frame at the full degrees**: the trivial frame (unit gauges, framed orders `p`) on the base
presentation with the degrees modulo `p`. -/
def fullDegreeFrame : FramedProductData (fullBase D p) (fullPalette D p C.entryPositive) :=
  trivialFrame _ _ C.tagPeriod C.tag_period_positive (fullBase_leftRoots C)
    C.tagPeriod C.tag_period_positive (fullBase_rightRoots C)

theorem fullDegreeFrame_leftFramedOrder : (fullDegreeFrame C).leftFramedOrder = p := rfl
theorem fullDegreeFrame_rightFramedOrder : (fullDegreeFrame C).rightFramedOrder = p := rfl

/-- **The frame at the full degrees has the matrix of the datum.** -/
theorem fullDegreeFrame_block (x y : Fin q) :
    (fullDegreeFrame C).presentation.block x y = D.presentation.block x y := by
  change 1 * D.presentation.block x y * 1 = _
  rw [one_mul, mul_one]

/-- The empty words realise the shifts of the frame at the full degrees. -/
def fullDegreeShiftWords : FramedProductShiftWords (fullDegreeFrame C) where
  leftWord := []
  left_grade := Fin.ext (by simp [gradedProductResidue, fullDegreeFrame, trivialFrame, fullPalette])
  leftTable x := by simp [gradedProductTable, fullDegreeFrame, trivialFrame]
  rightWord := []
  right_grade := Fin.ext (by simp [gradedProductResidue, fullDegreeFrame, trivialFrame, fullPalette])
  rightTable y := by simp [gradedProductTable, fullDegreeFrame, trivialFrame]

set_option backward.isDefEq.respectTransparency false in
/-- **Every left field of the frame at the full degrees is a product of left fields of the datum** whose grades
add up to its degree modulo the local order. -/
theorem fullDegreeFrame_leftWord (μ : Fin (fullDegreeFrame C).presentation.leftFields.length) :
    ∃ dw : List (Fin D.presentation.leftFields.length),
      (dw.map (Loc).left_grade).sum % (Loc).leftOrder =
        (fullDegreeFrame C).residuePalette.left_grade μ % (Loc).leftOrder ∧
      (fullDegreeFrame C).presentation.leftFields.get μ = gradedProductTable D.presentation.leftFields dw := by
  obtain ⟨degree, word, hdeg, hres, read⟩ := framedProductFieldLabel_hasWordWitness (fullBase D p).leftFields
    p C.entryPositive (fun mark => ⟨(fullPalette D p C.entryPositive).left_grade mark,
      (fullPalette D p C.entryPositive).leftGrade_lt mark⟩) C.tagPeriod C.tag_period_positive
    (fullBase_leftRoots C) (fun _ => (1 : D.presentation.field.K)) p p μ
  have hval : (fullDegreeFrame C).presentation.leftFields.get μ = gradedProductTable (fullBase D p).leftFields word := by
    funext x
    have := congrFun read x
    simp only [framedNormalizedTable, inv_one, one_pow, one_mul] at this
    exact this
  refine ⟨word.map leftOrigin, ?_, ?_⟩
  · have hsum := congrArg Fin.val hres
    simp only [gradedProductResidue] at hsum
    have hμ : (fullDegreeFrame C).residuePalette.left_grade μ = degree.val % p := hdeg.symm
    rw [hμ, Nat.mod_mod_of_dvd _ (local_leftOrder_dvd (D := D) (p := p)), List.map_map]
    refine Eq.trans ?_ (gradeLaw_of_dvd _ word (local_leftOrder_dvd (D := D) (p := p)) _ hsum)
    congr 2
    exact List.map_congr_left fun ν _ => (leftOrigin_spec ν).1.symm
  · rw [hval]
    funext x
    exact (gradedProductTable_leftOrigin word x).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Every right field of the frame at the full degrees is a product of right fields of the datum.** -/
theorem fullDegreeFrame_rightWord (μ : Fin (fullDegreeFrame C).presentation.rightFields.length) :
    ∃ dw : List (Fin D.presentation.rightFields.length),
      (dw.map (Loc).right_grade).sum % (Loc).rightOrder =
        (fullDegreeFrame C).residuePalette.right_grade μ % (Loc).rightOrder ∧
      (fullDegreeFrame C).presentation.rightFields.get μ = gradedProductTable D.presentation.rightFields dw := by
  obtain ⟨degree, word, hdeg, hres, read⟩ := framedProductFieldLabel_hasWordWitness (fullBase D p).rightFields
    p C.entryPositive (fun mark => ⟨(fullPalette D p C.entryPositive).right_grade mark,
      (fullPalette D p C.entryPositive).rightGrade_lt mark⟩) C.tagPeriod C.tag_period_positive
    (fullBase_rightRoots C) (fun _ => (1 : D.presentation.field.K)) p p μ
  have hval : (fullDegreeFrame C).presentation.rightFields.get μ = gradedProductTable (fullBase D p).rightFields word := by
    funext y
    have := congrFun read y
    simp only [framedNormalizedTable, inv_one, one_pow, one_mul] at this
    exact this
  refine ⟨word.map rightOrigin, ?_, ?_⟩
  · have hsum := congrArg Fin.val hres
    simp only [gradedProductResidue] at hsum
    have hμ : (fullDegreeFrame C).residuePalette.right_grade μ = degree.val % p := hdeg.symm
    rw [hμ, Nat.mod_mod_of_dvd _ (local_rightOrder_dvd (D := D) (p := p)), List.map_map]
    refine Eq.trans ?_ (gradeLaw_of_dvd _ word (local_rightOrder_dvd (D := D) (p := p)) _ hsum)
    congr 2
    exact List.map_congr_left fun ν _ => (rightOrigin_spec ν).1.symm
  · rw [hval]
    funext y
    exact (gradedProductTable_rightOrigin word y).symm

set_option backward.isDefEq.respectTransparency false in
/-- **Every left weight of the datum is a left field of the frame at every permitted degree**: a left field of
the datum of grade `ρ` modulo the local order is a field of the frame at every degree `r` modulo `p` with
`r ≡ ρ`. -/
theorem fullDegreeFrame_leftLabel (m : Fin D.presentation.leftFields.length) (r : Fin p)
    (hr : r.val % (Loc).leftOrder = (Loc).left_grade m) :
    ∃ μ : Fin (fullDegreeFrame C).presentation.leftFields.length,
      (fullDegreeFrame C).residuePalette.left_grade μ = r.val ∧
      (fullDegreeFrame C).presentation.leftFields.get μ = D.presentation.leftFields.get m := by
  have hmem : D.presentation.leftFields.get m ∈ leftFamilies D p r := by
    simp only [leftFamilies, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨m, hr, rfl⟩
  obtain ⟨ν, hνg, hνf⟩ := exists_framedTableFieldLabel (leftFamilies D p) r _ hmem
  obtain ⟨μ, hμg, hμf⟩ := exists_framedProductFieldLabel (fullBase D p).leftFields p C.entryPositive
    (fun mark => ⟨(fullPalette D p C.entryPositive).left_grade mark,
      (fullPalette D p C.entryPositive).leftGrade_lt mark⟩) C.tagPeriod C.tag_period_positive
    (fullBase_leftRoots C) (fun _ => (1 : D.presentation.field.K)) p p C.entryPositive C.entryPositive
    (dvd_refl _) (dvd_refl _) (fun _ => one_pow _) r.val ν
    (Fin.ext (by simp only [fullPalette, hνg, Nat.mod_eq_of_lt r.isLt]))
  refine ⟨μ, hμg.trans (Nat.mod_eq_of_lt r.isLt), ?_⟩
  change (framedTableFieldList _).get μ = _
  rw [hμf]
  funext x
  simp only [framedNormalizedTable, inv_one, one_pow, one_mul]
  exact congrFun hνf x

set_option backward.isDefEq.respectTransparency false in
/-- **Every right weight of the datum is a right field of the frame at every permitted degree.** -/
theorem fullDegreeFrame_rightLabel (m : Fin D.presentation.rightFields.length) (r : Fin p)
    (hr : r.val % (Loc).rightOrder = (Loc).right_grade m) :
    ∃ μ : Fin (fullDegreeFrame C).presentation.rightFields.length,
      (fullDegreeFrame C).residuePalette.right_grade μ = r.val ∧
      (fullDegreeFrame C).presentation.rightFields.get μ = D.presentation.rightFields.get m := by
  have hmem : D.presentation.rightFields.get m ∈ rightFamilies D p r := by
    simp only [rightFamilies, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨m, hr, rfl⟩
  obtain ⟨ν, hνg, hνf⟩ := exists_framedTableFieldLabel (rightFamilies D p) r _ hmem
  obtain ⟨μ, hμg, hμf⟩ := exists_framedProductFieldLabel (fullBase D p).rightFields p C.entryPositive
    (fun mark => ⟨(fullPalette D p C.entryPositive).right_grade mark,
      (fullPalette D p C.entryPositive).rightGrade_lt mark⟩) C.tagPeriod C.tag_period_positive
    (fullBase_rightRoots C) (fun _ => (1 : D.presentation.field.K)) p p C.entryPositive C.entryPositive
    (dvd_refl _) (dvd_refl _) (fun _ => one_pow _) r.val ν
    (Fin.ext (by simp only [fullPalette, hνg, Nat.mod_eq_of_lt r.isLt]))
  refine ⟨μ, hμg.trans (Nat.mod_eq_of_lt r.isLt), ?_⟩
  change (framedTableFieldList _).get μ = _
  rw [hμf]
  funext y
  simp only [framedNormalizedTable, inv_one, one_pow, one_mul]
  exact congrFun hνf y

/-! ### Even, cyclic, of finite raw type -/

theorem gradedProductTable_cons {α K : Type*} [Field K] (fields : List (α → K)) (μ : Fin fields.length)
    (word : List (Fin fields.length)) :
    gradedProductTable fields (μ :: word) = fields.get μ * gradedProductTable fields word := by
  simp [gradedProductTable]

theorem gradedProductTable_append {α K : Type*} [Field K] (fields : List (α → K))
    (a b : List (Fin fields.length)) :
    gradedProductTable fields (a ++ b) = gradedProductTable fields a * gradedProductTable fields b := by
  simp [gradedProductTable]

/-- A word of left fields of the frame is a word of left fields of the datum with the same table and a grade sum
congruent modulo the local order. -/
theorem fullDegreeFrame_leftWords (word : List (Fin (fullDegreeFrame C).presentation.leftFields.length)) :
    ∃ dw : List (Fin D.presentation.leftFields.length),
      (dw.map (Loc).left_grade).sum % (Loc).leftOrder =
        (word.map (fullDegreeFrame C).residuePalette.left_grade).sum % (Loc).leftOrder ∧
      gradedProductTable (fullDegreeFrame C).presentation.leftFields word =
        gradedProductTable D.presentation.leftFields dw := by
  induction word with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons μ t ih =>
    obtain ⟨dt, hdt, ht⟩ := ih
    obtain ⟨dμ, hdμ, hμ⟩ := fullDegreeFrame_leftWord C μ
    refine ⟨dμ ++ dt, ?_, ?_⟩
    · rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, Nat.add_mod, hdμ, hdt,
        ← Nat.add_mod]
    · rw [gradedProductTable_cons, gradedProductTable_append, hμ, ht]
      rfl

theorem fullDegreeFrame_rightWords (word : List (Fin (fullDegreeFrame C).presentation.rightFields.length)) :
    ∃ dw : List (Fin D.presentation.rightFields.length),
      (dw.map (Loc).right_grade).sum % (Loc).rightOrder =
        (word.map (fullDegreeFrame C).residuePalette.right_grade).sum % (Loc).rightOrder ∧
      gradedProductTable (fullDegreeFrame C).presentation.rightFields word =
        gradedProductTable D.presentation.rightFields dw := by
  induction word with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons μ t ih =>
    obtain ⟨dt, hdt, ht⟩ := ih
    obtain ⟨dμ, hdμ, hμ⟩ := fullDegreeFrame_rightWord C μ
    refine ⟨dμ ++ dt, ?_, ?_⟩
    · rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, Nat.add_mod, hdμ, hdt,
        ← Nat.add_mod]
    · rw [gradedProductTable_cons, gradedProductTable_append, hμ, ht]
      rfl

theorem fullDegree_localPalette :
    FramedCyclicPresentation.localPalette (fullDegreeFrame C) p = (fullDegreeFrame C).residuePalette :=
  (fullDegreeFrame C).residuePalette.phaseLoosened_eq_of_orders_dvd (dvd_refl p) (dvd_refl p)

theorem odd_of_mod_even {a b d : ℕ} (hd : Even d) (h : a % d = b % d) (hb : Odd b) : Odd a := by
  have h2 : 2 ∣ d := even_iff_two_dvd.mp hd
  rw [Nat.odd_iff] at hb ⊢
  rw [← Nat.mod_mod_of_dvd a h2, h, Nat.mod_mod_of_dvd b h2, hb]

/-- **The frame at the full degrees is even at the period**: the period is a power of two, the framed orders are
the period, and an odd word of fields of the frame is a word of fields of the datum of odd grade sum modulo the
even local order, whose table is zero. -/
theorem isEvenDatum_fullDegreeFrame (even : FramedCyclicPresentation.IsEvenDatum D p) :
    FramedCyclicPresentation.IsEvenDatum (fullDegreeFrame C) p := by
  have hloc := fullDegree_localPalette C
  have eL : Even (Loc).leftOrder := even.leftEven
  have eR : Even (Loc).rightOrder := even.rightEven
  have pE : Even p := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp eL).trans (local_leftOrder_dvd (D := D) (p := p)))
  refine ⟨even.entryPower, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hloc]; exact even.entryPower
  · rw [hloc]; exact even.entryPower
  · rw [hloc]; exact pE
  · rw [hloc]; exact pE
  · intro word odd
    rw [hloc] at odd
    obtain ⟨dw, hdw, ht⟩ := fullDegreeFrame_leftWords C word
    rw [ht]
    apply even.leftOddZero
    exact odd_of_mod_even eL hdw odd
  · intro word odd
    rw [hloc] at odd
    obtain ⟨dw, hdw, ht⟩ := fullDegreeFrame_rightWords C word
    rw [ht]
    apply even.rightOddZero
    exact odd_of_mod_even eR hdw odd

/-- **The frame at the full degrees has a cyclic presentation at the entry period.** -/
theorem exists_fullDegreeCyclic :
    Nonempty (FramedCyclicPresentation (fullDegreeFrame C) p) := by
  refine (fullDegreeFrame C).exists_cyclicPresentation p C.q_pos C.entryPositive
    (fun i j => by rw [fullDegreeFrame_block]; exact C.entryPeriodic i j) ?_
  have h := C.local_isHadamard C.q_pos
  have e : (fun i j => (fullBase D p).field.complexEmbedding ((fullDegreeFrame C).presentation.block i j)) =
      fun i j => D.presentation.field.complexEmbedding (D.presentation.block i j) :=
    funext fun i => funext fun j => by rw [fullDegreeFrame_block]; rfl
  rw [e]
  exact h

/-- **Finite raw type passes to every cyclic presentation of the frame at the full degrees.** -/
theorem hasFiniteRawType_fullDegree (raw : C.HasFiniteRawType)
    (C' : FramedCyclicPresentation (fullDegreeFrame C) p) : C'.HasFiniteRawType := by
  rw [FramedCyclicPresentation.finiteRawType_iff_local]
  intro n word
  refine ((fullDegreeFrame C).finite_localUnmarkedRays_iff_of_wordShift (fullDegreeShiftWords C) p
    C'.entryPeriodic).mpr ?_
  apply finite_unmarkedRays_fullPalette
  exact (ResidueBoundaryGadget.unmarkedRays_finite_iff_all_charges _ word).mpr
    ((C.finiteRawType_iff_local.mp raw) n word)

end SymPlGH.TwoSorted.FullDegree
