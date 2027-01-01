module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopySlotTwist
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacSymm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The base of the strand of a vacuum lift of the cell at the vacuum lifts of the shores of any pair
(Section 15)

Section 15 (`c_(Y,X) c_(X,Y) = 1` for the lifts), Lemma 15.17.

At the cell of a support pair (`RNatCell`), for the vacuum lift `x` of the cell and a vacuum lift `b` of the cell
carried to any position pair `c` (a vacuum lift of the shores of `c`):

* `copyStrandPassF_lift_hom`: the passage of the strand of `x` through the carried lift is the crossing of the two
  lifts (`Alpha.liftCross`);
* `copyLiftCross`, `copyLiftCross_hom`: the crossing of the carried lift through `x`, as a map of words over the
  alphabet of all the shores; it is the adjoint of the passage of the strand, since the crossings of the vacuum lifts
  of the shores are inverse (`famVacLifts_symm`) and the passage is unitary;
* `copyLiftBase`, `copyLift_hBase`: **the transported passage of the strand of `x` through the carried lift, read on
  the coordinates of the cell (`copyStrandRows`, `copyStrandCols`), is the adjoint of the transported crossing of the
  carried lift through `x`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record


open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Generic

/-- A left inverse of a map with a right inverse is the right inverse. -/
theorem eq_of_left_inv_of_right_inv {C : Type*} [Category C] {X Y : C} {p : X ⟶ Y} {q a : Y ⟶ X} (hq : q ≫ p = 𝟙 _)
    (ha : p ≫ a = 𝟙 _) : q = a := by
  rw [← Category.comp_id q, ← ha, ← Category.assoc, hq, Category.id_comp]

end Generic



namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY Notation.LObjY Notation.CTY Notation.FBWY Notation.BWY Notation.FWAY Notation.WAY
  Notation.UcY Notation.FmY

set_option hygiene false in
local notation "FLC" => Detectors.Alpha.liftCross (D := FExtY) (S := FSidesY) (side := id)
  (fun k => ((FUnitY) k).toReal) (FVacY)

variable (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) × Fin (Y.M.outerFamily.slotCount Y.O.sort true))

/-- **The crossing of a vacuum lift of the shores of the pair `c` through the vacuum lift `x` of the cell**, as a
map of words over the alphabet of all the shores. -/
def copyLiftCross (x b : Bool) :
    @Quiver.Hom (Detectors.Alpha.AWords (FObjY)) _
      (cellWordAtPair Y.M Y.O c (FreeMonoidalCategory.of (Sum.inr (Sum.inr b))) ⊗ copyLiftLetter Y x)
      (copyLiftLetter Y x ⊗ cellWordAtPair Y.M Y.O c (FreeMonoidalCategory.of (Sum.inr (Sum.inr b)))) :=
  InducedCategory.homMk (FLC (cellLiftSide Y.M Y.O c b) (cellLiftSide Y.M Y.O (cellPair₀ Y) x))

set_option hygiene false in
local notation "FSymY" => famVacLifts_symm Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (cellPair₀ Y) Y.lxfer

/-- **The crossing of a vacuum lift of the shores of `c` through the vacuum lift `x` of the cell is the adjoint of the
passage of the strand of `x` through it** (Section 15): the crossings are inverse
(`famVacLifts_symm`) and the passage is
unitary. -/
theorem copyLiftCross_hom (x b : Bool) :
    (copyLiftCross Y c x b).hom =
      (copyStrandPassFAdj Y x (cellWordAtPair Y.M Y.O c (FreeMonoidalCategory.of (Sum.inr (Sum.inr b))))).hom :=
  eq_of_left_inv_of_right_inv ((FSymY) (cellLiftSide Y.M Y.O c b) (cellLiftSide Y.M Y.O (cellPair₀ Y) x))
    (congrArg InducedCategory.Hom.hom
      (copyStrandPassF_unitary' Y x (cellWordAtPair Y.M Y.O c (FreeMonoidalCategory.of (Sum.inr (Sum.inr b))))))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
