module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableGradeK
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostStrandCable
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Paper.Section15CutsTestCutStrandCell
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The host comparison of lift data through a strand, read in the chart of all the shores (Lemma 15.17)

See Lemma 15.17.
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
  Notation.AXd Notation.FEDagY

variable (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (b : Bool)

set_option hygiene false in
local notation "c" => Y.gradeSortCode Hd

set_option hygiene false in
local notation "TLA" => TL ((AlphY).rword (Y.twoLetterWord b))

set_option hygiene false in
local notation "ZA" => Y.copyTestWord b

set_option hygiene false in
local notation "eA" => copyBaseEquiv Y (cellPair₀ Y) (Y.twoLetterWord b)

set_option maxHeartbeats 8000000 in
/-- The coordinates of a code beside a word `A` at a pair, through the copy of the code word, are the coordinates of
the code beside `A` read in the chart of all the shores. -/
theorem testGrade_cols_eq (d : PositionPair S.outer Y.O) :
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (c).U).symm.prodCongr (eA).symm)).trans
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (copyWordAt Y d (c).U) ZA).symm) =
    ((Equiv.prodAssoc _ _ _).symm.trans (Y.strandRRc c (Y.twoLetterWord b))).trans (CWE (TC c ++ TLA)) := by
  cases b <;> exact Equiv.ext fun _ => rfl

set_option maxHeartbeats 8000000 in
/-- The coordinates of a word `A` beside a code at a pair, read in the chart of all the shores. -/
theorem testGrade_rows_eq (d : PositionPair S.outer Y.O) :
    copyRowsAt Y ZA (copyWordAt Y d (c).U) eA (copyBaseEquiv Y d (c).U) =
    (Y.strandCCc c (Y.twoLetterWord b)).trans (CWE (TLA ++ TC c)) := by
  cases b <;> exact Equiv.ext fun _ => rfl


/-- The transport of the adjoint of the carried strand of the test is the adjoint of its transport. -/
theorem testCopyTransport_adj (U : CopyWords Y) :
    copyTransport Y ((Detectors.Alpha.AWords.dagger (FEDagY) (FObjY)).adjoint (Y.copyTestPass b U)) =
      (copyTransport Y (Y.copyTestPass b U))ᴴ := by
  have e := (Detectors.Alpha.Realized.realize_adjoint (FAlphY) (Y.copyTestPass b U).hom).symm
  show copyTransportE Y ((FAlphY).realize ((Detectors.Alpha.AWords.dagger (FEDagY) (FObjY)).adjoint
    (Y.copyTestPass b U)).hom) = (copyTransportE Y ((FAlphY).realize (Y.copyTestPass b U).hom))ᴴ
  exact (congrArg (copyTransportE Y) e).trans (copyTransportE_adjoint Y _)

set_option maxHeartbeats 8000000 in
/-- **The adjoint of the read carried strand of the test through the grade word at a pair, read in the chart of all
the shores.** -/
theorem testGrade_k_read (d : PositionPair S.outer Y.O) :
    Y.strandHostK c ZA (eA) (Y.copyTestPass b) d =
      ((copyTransport Y ((Detectors.Alpha.AWords.dagger (FEDagY) (FObjY)).adjoint
        (Y.copyTestPass b (copyWordAt Y d (c).U)))).submatrix (CWE (TLA ++ TC c)) (CWE (TC c ++ TLA))).submatrix
        (Y.strandCCc c (Y.twoLetterWord b)) ((Equiv.prodAssoc _ _ _).symm.trans (Y.strandRRc c (Y.twoLetterWord b))) := by
  have h1 := adj_read_eq (Y.testCopyTransport_adj b (copyWordAt Y d (c).U))
    ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (copyWordAt Y d (c).U) ZA).symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y ZA (copyWordAt Y d (c).U)).symm)
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (c).U).symm.prodCongr (eA).symm))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((eA).symm.prodCongr (copyBaseEquiv Y d (c).U).symm))
    (⇑(copyRowsAt Y ZA (copyWordAt Y d (c).U) (eA) (copyBaseEquiv Y d (c).U)))
    (⇑(((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y d (c).U).symm.prodCongr (eA).symm)).trans
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y (copyWordAt Y d (c).U) ZA).symm)))
    (funext fun _ => rfl) (funext fun _ => rfl)
  have h2 := sub_trans_eq (copyTransport Y ((Detectors.Alpha.AWords.dagger (FEDagY) (FObjY)).adjoint
    (Y.copyTestPass b (copyWordAt Y d (c).U)))) (Y.testGrade_rows_eq Hd b d) (Y.testGrade_cols_eq Hd b d)
  kernel_exact h1.trans h2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
