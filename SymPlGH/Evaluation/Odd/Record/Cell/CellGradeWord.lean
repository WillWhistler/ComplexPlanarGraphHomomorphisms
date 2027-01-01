module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The grade code at the cell of a support pair on the word of the squares of the two probes (Section 15)

Lemma 15.17 (the grades `G = G_R × G_L`: the twisted product of the codes of the two probes),
Lemma 15.17 (a code given on a word over the alphabet of the cell, with its product and unit before scaling),
Lemma 15.17 (the grade code among the codes of the cell), Lemma 15.23 (the entries lie
in a number field).

At the cell of a support pair (`RNatCell`), at the whole corner, with orthonormal coordinates of the position of the
cell (`gradeVe`, from `exists_cellCorner`):

* `gradeWord`: the word `(P_R P_R)(P_L P_L)` of the squares of the two probes over the alphabet of the cell;
* `gradeCode`: **the grade code**, the range Frobenius algebra of the twisted product of the codes of the two probes
  (`cellGradeHost`) on the word;
* `gradeScale`: the scale `a = √r_R √r_L` of its product, with the unscaled product `a⁻¹ m` and the unscaled unit `a η`
  (`gradeMul₀`, `gradeUnit₀`, `gradeCode_mul`, `gradeCode_unit`, `gradeScale_mul_inv`);
* `gradeCode_e_actual`, `gradeMul₀_actual`, `gradeUnit₀_actual`: the projection, the unscaled product and the unscaled
  unit are actual (`cellGradeHost_actual`, the joint crossing being actual by `cellLastCross_actual`);
* `gradeScale_field`, `gradeScale_inv_field`: the two scales are values of nonzero elements of the field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.AWY Notation.AtY

/-! ### The corner of the cell -/

/-- Orthonormal coordinates of the position of the cell at the whole corner exist (`exists_cellCorner`). -/
theorem exists_gradeCorner : ∃ (r' : ℕ) (Ve : Matrix (Fin Y.O.k) (Fin r') ℂ),
    CornerData (cornerAlg (corner_one Y.O.res)) Ve ∧
      Ve * Veᴴ = (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR) : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) :=
  Y.M.exists_cellCorner Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)

/-- The number of coordinates of the position of the cell. -/
def gradeR' : ℕ := Classical.choose Y.exists_gradeCorner

/-- **Orthonormal coordinates of the position of the cell** at the whole corner. -/
def gradeVe : Matrix (Fin Y.O.k) (Fin Y.gradeR') ℂ := Classical.choose (Classical.choose_spec Y.exists_gradeCorner)

/-- The grade vector is corner data. -/
theorem gradeVe_corner : CornerData (cornerAlg (corner_one Y.O.res)) Y.gradeVe :=
  (Classical.choose_spec (Classical.choose_spec Y.exists_gradeCorner)).1

/-- The range of the grade vector is the position of the cell. -/
theorem gradeVe_pos :
    Y.gradeVe * Y.gradeVeᴴ =
      (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR) : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) :=
  (Classical.choose_spec (Classical.choose_spec Y.exists_gradeCorner)).2

/-- The range of the grade vector lies in the corner algebra. -/
theorem gradeVe_mem : Y.gradeVe * Y.gradeVeᴴ ∈ cornerAlg (corner_one Y.O.res) := by
  rw [gradeVe_pos]
  exact (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)).2

open scoped Notation.GH

set_option hygiene false in
local notation "GHA" => cellGradeHost_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

/-! ### The grade code on the word of the squares -/

/-- **The word of the squares of the two probes**, `(P_R P_R)(P_L P_L)`, over the alphabet of the cell. -/
abbrev gradeWord : Detectors.Alpha.AWords (LObjY) :=
  (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl true))) ⊗
    (FreeMonoidalCategory.of (Sum.inr (Sum.inl false)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false)))

set_option maxHeartbeats 8000000 in
/-- **The grade code of the cell** on the word of the squares of the two probes (for Lemma 15.17). -/
def gradeCode : RangeFrobenius (AWY) Y.gradeWord :=
  RangeFrobenius.toAWords Y.gradeWord (GH)

/-- **The scale of the product of the grade code**: the product of the square roots of the traces of the atoms of the
two codes. -/
def gradeScale : ℂ := ((Real.sqrt ((AtY) true).r : ℝ) : ℂ) * ((Real.sqrt ((AtY) false).r : ℝ) : ℂ)

/-- The grade scale is nonzero. -/
theorem gradeScale_ne : Y.gradeScale ≠ 0 := by
  have h : ∀ b, ((Real.sqrt ((AtY) b).r : ℝ) : ℂ) ≠ 0 := fun b => by
    have hpos : (0 : ℝ) < ((AtY) b).r := by exact_mod_cast ((AtY) b).pos
    exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
  exact mul_ne_zero (h true) (h false)

/-- The unscaled product of the grade code. -/
def gradeMul₀ : Y.gradeWord ⊗ Y.gradeWord ⟶ Y.gradeWord := Y.gradeScale⁻¹ • Y.gradeCode.mul

/-- The unscaled unit of the grade code. -/
def gradeUnit₀ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.gradeWord := Y.gradeScale • Y.gradeCode.unit

set_option maxHeartbeats 8000000 in
/-- The multiplication of the grade code is the scaled base multiplication. -/
theorem gradeCode_mul : Y.gradeCode.mul = Y.gradeScale • Y.gradeMul₀ :=
  (smul_inv_smul₀ Y.gradeScale_ne Y.gradeCode.mul).symm

set_option maxHeartbeats 8000000 in
/-- The unit of the grade code is the inversely scaled base unit. -/
theorem gradeCode_unit : Y.gradeCode.unit = Y.gradeScale⁻¹ • Y.gradeUnit₀ :=
  (inv_smul_smul₀ Y.gradeScale_ne Y.gradeCode.unit).symm

set_option maxHeartbeats 8000000 in
/-- The underlying map of the unscaled unit of the grade code. -/
theorem gradeUnit₀_hom : Y.gradeUnit₀.hom = Y.gradeScale • (GH).unit :=
  rfl

/-- The grade scale times its inverse is `1`. -/
theorem gradeScale_mul_inv : Y.gradeScale * Y.gradeScale⁻¹ = 1 := mul_inv_cancel₀ Y.gradeScale_ne

/-! ### Actuality and the field -/

/-- **The scale of the product of the grade code is the value of a nonzero element of the field.** -/
theorem gradeScale_field :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.gradeScale := by
  obtain ⟨tR, hR0, hR⟩ := cellGradeSqrt_field Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw true
  obtain ⟨tL, hL0, hL⟩ := cellGradeSqrt_field Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw false
  exact ⟨tR * tL, mul_ne_zero hR0 hL0, by rw [map_mul, hR, hL]; rfl⟩

/-- **The scale of the unit of the grade code is the value of a nonzero element of the field.** -/
theorem gradeScale_inv_field :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.gradeScale⁻¹ := by
  obtain ⟨t, ht0, ht⟩ := Y.gradeScale_field
  exact ⟨t⁻¹, inv_ne_zero ht0, by rw [map_inv₀, ht]⟩

set_option maxHeartbeats 8000000 in
/-- **The projection of the grade code is actual.** -/
theorem gradeCode_e_actual : Y.gradeCode.e.hom ∈ (EActY).actual :=
  (GHA).1

set_option maxHeartbeats 8000000 in
/-- **The product of the grade code is actual.** -/
theorem gradeCode_mul_actual : Y.gradeCode.mul.hom ∈ (EActY).actual :=
  RangeFrobenius.toAWords_mul_mem (EActY) Y.gradeWord (GH) (GHA).2.1

set_option maxHeartbeats 8000000 in
/-- **The unscaled product of the grade code is actual**: the inverse of its scale is a value of the field. -/
theorem gradeMul₀_actual : Y.gradeMul₀.hom ∈ (EActY).actual := by
  obtain ⟨t, ht0, ht⟩ := Y.gradeScale_field
  have h := cellExtAct_fieldSmul Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw t⁻¹ (inv_ne_zero ht0) Y.gradeCode_mul_actual
  rw [map_inv₀, ht] at h
  exact h

set_option maxHeartbeats 8000000 in
/-- **The unscaled unit of the grade code is actual**: its scale is a value of the field. -/
theorem gradeUnit₀_actual : Y.gradeUnit₀.hom ∈ (EActY).actual := by
  obtain ⟨t, ht0, ht⟩ := Y.gradeScale_field
  rw [gradeUnit₀_hom, ← ht]
  exact cellExtAct_fieldSmul Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw t ht0 (GHA).2.2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
