module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeUnitConj
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeSortCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPassB2
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# B2 at the unit, the product and the passages of the grade code of the cell (Section 15)

Lemmas 15.16 and 15.17 (the grades), Lemma 15.17.

At the cell of a support pair, for the grade code as a code on the word of the squares of the two probes
(`gradeWordCode`, `gradeLetterPasses`): `conjLift_gradeUnit`, `conjLift_gradeMul`, `conjLift_gradePass`, in the form of
the slot-conjugate class carried by the lifts (`ConjLiftForm`), from the conjugates of its unscaled unit
(`conjNat_gradeUnit₀`) and its map back (`gradeRetr_back`); and at its passages realized on the word of its
realization list (`conjLift_gradeSortPass`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

open SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY
  Notation.EWY Notation.JCY_2 Notation.TEY Notation.RY Notation.crLetterY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Unit₀Y Notation.Mul₀Y Notation.AtY


variable {Y}

variable (Y) in
/-- **B2 at the passages of the grade code realized on the word of its realization list.** -/
theorem conjLift_gradeSortPass (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (hper : 2 < period)
    (b : Bool) : ConjLiftForm (Y := Y) ((Y.sortRealized (Y.gradeSortCode Hd) hper).pass b) :=
  conjLift_sortPass (Y.gradeSortCode Hd) hper conjNat_gradeUnit₀ gradeRetr_actual gradeRetr_ne gradeRetr_back b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
