module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostStrandReadGrade
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostStrandGradeCore
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Paper.Section15CutsTestCutStrandCell
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The host comparison of the grade code through the test of a side (Lemma 15.17)

See Lemma 15.17.

* `testGrade_hostCableK`: **the host comparison of the grade code with its lift data through the test of a side**
  (`StrandHostCableK` at the square of the probe, its carried word, the carried strand of the test and the carried
  pair `P_DD`), from its reading in the chart of all the shores (`testGrade_strand_of_E`) and the comparison there
  (`testGrade_core`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY Notation.WAY Notation.TT Notation.TxW Notation.RRc Notation.CCc Notation.BXc
  Notation.FExtY Notation.FSidesY Notation.FVacY Notation.FObjY

open scoped Notation.WuC Notation.ALc Notation.ARc Notation.RHc Notation.FullCY Notation.HFc Notation.LtSc Notation.AXd
  Notation.GAc Notation.HAc Notation.AAc Notation.AQc Notation.CBc Notation.TDc Notation.KXc

set_option maxHeartbeats 1600000 in
/-- **The host comparison of the grade code with its lift data through the test of a side** (Lemma 15.17). -/
theorem testGrade_hostCableK (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (b : Bool) :
    Y.StrandHostCableK (Y.gradeSortCode Hd) (Y.gradeLiftData Hd) (A := (Y.testCutStrand b).obj)
      (Y.testCutStrand b).copyObj (Y.testCutStrand b).copyCoords (Y.testCutStrand b).copyPass
      (Y.copyTestCut b) := by
  kernel_exact kapp% @StrandHostCableK.intro q P R₀ D period inferInstance pair S C finite inferInstance
    inferInstance Y (Y.gradeSortCode Hd) (Y.gradeLiftData Hd) (Y.testCutStrand b).obj (Y.testCutStrand b).copyObj
    (Y.testCutStrand b).copyCoords (Y.testCutStrand b).copyPass (Y.copyTestCut b)
    (fun (d : PositionPair S.outer Y.O) => kapp% @testGrade_strand_of_E q P R₀ D period inferInstance pair S C finite inferInstance
      inferInstance Y Hd b (fun (d' : PositionPair S.outer Y.O) => Y.testGrade_core b Hd d') d)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
