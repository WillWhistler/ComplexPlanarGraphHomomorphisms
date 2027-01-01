module

public import SymPlGH.Problem.FramedInitialDecoderLabels
public import SymPlGH.Problem.BlackFace.BlackFaceOriginalMarkedSite
public import SymPlGH.Problem.NativeRight.NativeRightTailMateLabel

/-!
# The field inlet of an original right vertex

The printed arm word fixes the entering carry and its return at source
one. The marked point uses the original mark list at that same vertex.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted FieldReaderCycle RightCarryLabel
open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)

local notation "pal" => D.residuePalette
abbrev InitialRightSiteInlet.Input := FieldedNonzeroConnectedInput D.residuePalette
open InitialRightSiteInlet

variable (x : Input D) (v : Fin x.val.val.val.val.graph.val.rightVertices)


/-- The arm count is taken from the original numbered right site. -/
def initialRightSiteArmCount : ℕ :=
  (checkerboardArmWord (checkerboardPrintedSiteRow x.val.val.val.val.graph (.inr v))).length

/-- Twice the arm count of the initial right site is the degree of the right vertex. -/
theorem initialRightSiteArmCount_twice :
    2 * initialRightSiteArmCount D x v = x.val.val.val.val.graph.val.rightDegree v := by
  let seed := (fieldedNonzeroConnectedSeedProgram pal).run x
  exact checkerboardPrintedArmCount_twice_degree D.presentation seed.val (.inr v) (seed.property.2 (.inr v))

/-- The finite product label is read at the unchanged original vertex. -/
def initialRightSiteMark : Fin D.presentation.rightFields.length :=
  D.rightFramedWordLabelProgram.run (x.val.val.val.val.rightMarks v)

/-- The right field of the initial right site mark is the graded product of the right fields of the
    vertex's marks. -/
theorem initialRightSiteMark_table :
    D.presentation.rightFields.get (initialRightSiteMark D x v) =
      gradedProductTable D.presentation.rightFields (x.val.val.val.val.rightMarks v) :=
  (D.rightFramedWordLabelProgram_spec (x.val.val.val.val.rightMarks v)).2

variable (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2^a)
  (one : NativeSourceUnit period phasePeriod)

local notation "m" => initialRightSiteArmCount D x v
local notation "old" => endsAt divides twoPower one m
set_option quotPrecheck false in
local notation "ret" => (endsAt divides twoPower one m).mate
local notation "mark" => initialRightSiteMark D x v

private theorem old_charge (rightDivides : (pal).rightOrder ∣ period) :
    ((2 * (old).power.val : ℕ) : ZMod (pal).rightOrder) = ((2 * m : ℕ) : ZMod (pal).rightOrder) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (((Nat.mod_modEq m period).mul_left 2).of_dvd rightDivides)

set_option quotPrecheck false in
local notation "fieldCurrent" => ((2 * (ret).power.val : ℕ) : D.residuePalette.PortCurrent)

include divides twoPower one in
/-- The right field current is minus the mark grade of the site. -/
theorem initial_right_site_field_current (leftDivides : (pal).leftOrder ∣ period)
    (rightDivides : (pal).rightOrder ∣ period) :
    shoreComponent pal true fieldCurrent =
      -(EffectiveProduct.markGrade pal true (x.val.val.val.val.rightMarks v) : ZMod (pal).rightOrder) := by
  have oldResidue := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (x.val.val.val.property.1.2 v)
  have opposite := congrArg Prod.snd (mate_currents (R := pal) leftDivides rightDivides old)
  change ((2 * (ret).power.val : ℕ) : ZMod (pal).rightOrder) =
    -((2 * (old).power.val : ℕ) : ZMod (pal).rightOrder) at opposite
  change ((2 * (ret).power.val : ℕ) : ZMod (pal).rightOrder) = _
  rw [opposite,old_charge D x v divides twoPower one rightDivides,initialRightSiteArmCount_twice]
  exact congrArg Neg.neg oldResidue.symm

/-- The decoder's field input is a single marked point bearing
the original mark word, with the signed current of the original site. -/
def initialRightSiteFieldState (leftDivides : (pal).leftOrder ∣ period)
    (rightDivides : (pal).rightOrder ∣ period) :
    MarkedRectangularOperator pal Fin.elim0 (fun _ : Fin 1 => true) Fin.elim0 (fun _ => fieldCurrent) :=
  markedPointState pal true (x.val.val.val.val.rightMarks v) fieldCurrent
    (initial_right_site_field_current D x v divides twoPower one leftDivides rightDivides)

/-- The right site field state has, at colour `j`, the entry of the marked right field at `j`. -/
theorem initialRightSiteFieldState_table (leftDivides : (pal).leftOrder ∣ period)
    (rightDivides : (pal).rightOrder ∣ period) (j : Fin q) :
    (initialRightSiteFieldState D x v divides twoPower one leftDivides rightDivides).table
      (fun _ => Sum.inr j) Fin.elim0 =
        D.presentation.rightFields.get mark j := by
  rw [initialRightSiteFieldState, markedPointState_table, dite_eq_left (show shoreSide (Sum.inr j : Fin q ⊕ Fin q) = true from rfl),
    shoreWordValue_right, initialRightSiteMark_table]

end SymPlGH.Record
