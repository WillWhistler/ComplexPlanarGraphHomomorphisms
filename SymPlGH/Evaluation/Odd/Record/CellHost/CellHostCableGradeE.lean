module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableGradeK
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStepOneGradeE
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The host comparison of the grade code (Lemmas 15.16 and 15.17)

See Lemma 15.17.

* `gradeHostCable`: **the host comparison of the grade code with its lift data** (`gradeHostCable_of_E` at
  `stepOne_grade_K`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 100000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.RY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.passcY

without_info_trees
open scoped Notation.BBY

without_info_trees
open scoped Notation.UC

without_info_trees
open scoped Notation.WC

without_info_trees
open scoped Notation.FmY

without_info_trees
open scoped Notation.c0Y

without_info_trees
open scoped Notation.ExtF

without_info_trees
open scoped Notation.hLY

without_info_trees
open scoped Notation.hWY

without_info_trees
open scoped Notation.TC

without_info_trees
open scoped Notation.uLY

without_info_trees
open scoped Notation.WTF

without_info_trees
open scoped Notation.ActF

without_info_trees
open scoped Notation.SidesF

without_info_trees
open scoped Notation.FRealF

without_info_trees
open scoped Notation.LiftF

without_info_trees
open scoped Notation.VacF

without_info_trees
open scoped Notation.BothF

without_info_trees
open scoped Notation.FB

without_info_trees
open scoped Notation.GC

without_info_trees
open scoped Notation.ZC









without_info_trees
open scoped Notation.WL

without_info_trees
open scoped Notation.TL

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.CTY


without_info_trees
open scoped Notation.TZR'
without_info_trees
open scoped Notation.TZL'
without_info_trees
open scoped Notation.TVR'
without_info_trees
open scoped Notation.TVL'

without_info_trees
open scoped Notation.LiftsY_2

without_info_trees
open scoped Notation.URealY_2

without_info_trees
open scoped Notation.FixY_2

without_info_trees
open scoped Notation.HutY_2

without_info_trees
open scoped Notation.StrandY_2

without_info_trees
open scoped Notation.BraidedY

without_info_trees
open scoped Notation.FamY

without_info_trees
open scoped Notation.AWY

without_info_trees
open scoped Notation.HostY

without_info_trees
open scoped Notation.BWY

without_info_trees
open scoped Notation.WTY

without_info_trees
open scoped Notation.CRdY

without_info_trees
open scoped Notation.CRY

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.TT

without_info_trees
open scoped Notation.TxW

without_info_trees
open scoped Notation.RRc

without_info_trees
open scoped Notation.CCc

without_info_trees
open scoped Notation.BXc

variable {c c' : Y.CellSortCode}

without_info_trees
open scoped Notation.WuC

without_info_trees
open scoped Notation.ALc

without_info_trees
open scoped Notation.ARc

without_info_trees
open scoped Notation.RHc

without_info_trees
open scoped Notation.FullCY

without_info_trees
open scoped Notation.HFc

without_info_trees
open scoped Notation.LtSc

without_info_trees
open scoped Notation.AXd

without_info_trees
open scoped Notation.GAc

without_info_trees
open scoped Notation.HAc

without_info_trees
open scoped Notation.AAc

without_info_trees
open scoped Notation.AQc

without_info_trees
open scoped Notation.CBc

without_info_trees
open scoped Notation.TDc

without_info_trees
open scoped Notation.KXc


without_info_trees
open scoped Notation.FExtY

without_info_trees
open scoped Notation.FSidesY

without_info_trees
open scoped Notation.FUnitY

without_info_trees
open scoped Notation.FVacY

without_info_trees
open scoped Notation.FRngY

without_info_trees
open scoped Notation.FAlphY

without_info_trees
open scoped Notation.FObjY

without_info_trees
open scoped Notation.FFixY

without_info_trees
open scoped Notation.FHutY

without_info_trees
open scoped Notation.FLawY

without_info_trees
open scoped Notation.FBWY


without_info_trees
open scoped Notation.FWAY


without_info_trees
open scoped Notation.UcY

without_info_trees
open scoped Notation.ULY

without_info_trees
open scoped Notation.BTY

without_info_trees
open scoped Notation.FFamY


without_info_trees
open scoped Notation.CFamY


without_info_trees
open scoped Notation.KX


without_info_trees
open scoped Notation.EF


without_info_trees
open scoped Notation.EC

without_info_trees
open scoped Notation.crWord

without_info_trees
open scoped Notation.crLetter

without_info_trees
open scoped Notation.LFX


without_info_trees
open scoped Notation.QFX


without_info_trees
open scoped Notation.LCX


without_info_trees
open scoped Notation.QCX

without_info_trees
open scoped Notation.PFL

without_info_trees
open scoped Notation.FEDagY

without_info_trees
open scoped Notation.uX

without_info_trees
open scoped Notation.TLX

without_info_trees
open scoped Notation.CWE

without_info_trees
open scoped Notation.RZg

without_info_trees
open scoped Notation.RPg

without_info_trees
open scoped Notation.REg

without_info_trees
open scoped Notation.XPg

without_info_trees
open scoped Notation.KTg

without_info_trees
open scoped Notation.PJXg

set_option maxHeartbeats 8000000 in
/-- **The host comparison of the grade code with its lift data** (Lemma 15.17). -/
theorem gradeHostCable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) :
    Y.CellHostCable (Y.gradeSortCode Hd) (Y.gradeLiftData Hd) :=
  Y.gradeHostCable_of_E Hd (by
    kernel_exact fun (x : Bool) (d : PositionPair S.outer Y.O) => Y.stepOne_grade_K d x Hd)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
