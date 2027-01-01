module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellColumnTurned
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHeadPinScalar
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The column of the centre on the head pin blocks read on the letter (Lemma 15.17)

Lemma 15.17.

The renumbering `eWv` of the dual wire letter is the first coordinate (`RNatCell.eWv_apply`). So the head pin block of
the first fused letter read on the letter is the pin block in the renumbering of the column (`headPinBlock_zero_fst`),
and that of the second is its conjugate by the unitary `Ū` of the grade of `l(R, 1)` read on the letter
(`headPinBlock_one_fst`); the grade of `l(R, 1)` is `N − 1` (`rightHeadGrade_val`). With the column reading of the
centre (`cellQv_colScalar_root`) the column at a pin acts on the head pin block read through the factor `A`
(`1`, or `Ū` on the letter) by the scalar of the slice: `cellQv_colScalar_headPin`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Even.Record
open scoped Kronecker



namespace RNatCell

open scoped Notation.cSY Notation.HostY Notation.LObjY Notation.AlphY Notation.EActY Notation.YB Notation.CBaseY
  Notation.HB Notation.wT Notation.Eb Notation.Rb_2 Notation.cw Notation.dW_3 Notation.PbS Notation.QvK Notation.eWv

section Column

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

variable (hcup : cupWire Y ∈ (EActY).actual) (hv : [dW] = cellWord Y N R' X (Eb) (wT))
  (hu : List.append (((AlphY).rword (HostY).obj).map (cw)) [dW] = cellWord Y N R' X (Eb) ((HB) ⊗ (wT)))
  {e : (HostY).obj ⟶ (HostY).obj} {mu : (HostY).obj ⊗ (HostY).obj ⟶ (HostY).obj}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostY).obj} (K : CellWordCode Y (HostY).obj e mu u)


/-- **The grade of `l(R, 1)` is `N − 1`.** -/
theorem rightHeadGrade_val : (Charged.keptGradeOf period (Charged.chargeOf period
    (Charged.dletter period true Degree.one)) (Charged.isKeptD_one period true)).1 = period - 1 := by
  rw [Charged.keptGradeOf_val, Charged.chargeOf_dletter, Charged.letterEquiv_letter]
  simp only [↓reduceIte, Charged.grade, Degree.charge_one]
  exact Charged.negOne_val period

end Column

end RNatCell

end SymPlGH.Evaluation.Odd.Record
