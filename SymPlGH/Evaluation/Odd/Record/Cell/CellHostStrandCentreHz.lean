module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostStrandReadCentre
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The host comparison of the code of the centre through the strand of the test of a side (Lemma 15.17)

See Lemma 15.17. At the cell of a support pair:

* `testCentre_hostCableK`: **the host comparison of the code of the centre with its lift data through the test cut
  strand of a side**, at its carried word, coordinates, passages and carried cut (`testCentre_strand_of_E` at every
  pair).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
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

open scoped Notation.ExtCY_2 Notation.EDagY Notation.EActY Notation.AlphY Notation.RngY Notation.LObjY Notation.RY
  Notation.EWY Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.UC Notation.WC Notation.FmY Notation.c0Y
  Notation.ExtF Notation.hLY Notation.hWY Notation.TC Notation.uLY Notation.WTF Notation.ActF Notation.SidesF
  Notation.FRealF Notation.LiftF Notation.VacF Notation.BothF Notation.FB Notation.WL
  Notation.TL Notation.CBaseY Notation.CTY Notation.LiftsY_2
  Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY Notation.AWY
  Notation.HostY Notation.BWY Notation.WTY Notation.CRdY Notation.CRY Notation.WAY Notation.FExtY
  Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY Notation.FAlphY Notation.FObjY Notation.FFixY
  Notation.FHutY Notation.FLawY Notation.FBWY Notation.FWAY Notation.CWE Notation.WuC Notation.ALc Notation.ARc
  Notation.AXd Notation.FEDagY Notation.ZC Notation.FVF Notation.FEWY

variable (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (b : Bool)

/-- **The host comparison of the code of the centre with its lift data through the strand of the test of a side**
(Lemma 15.17): at the test cut strand, its carried word, coordinates, passages and carried cut. -/
theorem testCentre_hostCableK :
    Y.StrandHostCableK (Y.centreSortCode Hz) (Y.centreLiftData Hz) (A := (Y.testCutStrand b).obj)
      (Y.testCutStrand b).copyObj (Y.testCutStrand b).copyCoords (Y.testCutStrand b).copyPass (Y.copyTestCut b) := by
  kernel_exact kapp% @StrandHostCableK.intro q P R₀ D period inferInstance pair S C finite inferInstance inferInstance Y
    (Y.centreSortCode Hz)
    (Y.centreLiftData Hz) (Y.testCutStrand b).obj (Y.testCutStrand b).copyObj (Y.testCutStrand b).copyCoords
    (Y.testCutStrand b).copyPass (Y.copyTestCut b)
    (fun d : PositionPair S.outer Y.O => Y.testCentre_strand_of_E Hz b d)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
