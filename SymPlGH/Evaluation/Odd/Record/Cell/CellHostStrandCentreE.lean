module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellHostStrandCentreSymm
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStepOneVacK
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The transported passage of the realized word of the vacuum lifts of a position pair through the square of the probe
of a side, on the range of the test, as the transported adjoint strand of the test (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17, at the cell of a support pair, for the strand of the test of a side `b` (the total-zero pair
`P_DD` on the square of the probe, carried to the pair of the cell) and the code of the centre:

* `testCentre_E`: **the transported passage of the realized word of the vacuum lifts of `d` through the realization
  word of the square of the probe, after the transported range of the vacuum pair of `d` beside the range of the
  test, is the transported adjoint strand of the test through the word of the centre code carried to `d`**;
* `testCentre_K`: the same after the range, in the comparison form `X R = K R`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 100000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger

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
open scoped Notation.FVF

without_info_trees
open scoped Notation.FEWY

without_info_trees
open scoped Notation.FBWY

without_info_trees
open scoped Notation.CWE

without_info_trees
open scoped Notation.jFY_FDagY_etc

variable (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (b : Bool)

set_option hygiene false in
local notation "TLA" => TL ((AlphY).rword (Y.twoLetterWord b))

set_option hygiene false in
local notation "JT" => (Y.copyTestIncl b ≫ (FAlphY).rincl (Y.copyTestWord b))

set_option maxHeartbeats 1600000 in
/-- **The transported passage of the realized word of the vacuum lifts of `d` through the realization word of the
square of the probe, after the transported range of the vacuum pair of `d` beside the range of the test, is the
transported adjoint strand of the test through the word of the centre code carried to `d`** (Lemmas 15.16 and
15.17), read on the coordinates of the cell. -/
theorem testCentre_E (d : PositionPair S.outer Y.O) :
    (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLA)).hom ≫
        (FB).pairRealPass (.inr (.inr d.1)) (.inr (.inl d.2)) (TLA) ≫
          ((ExtF).appendIso (TLA) (TC (ZC))).inv)).submatrix
        (CWE (TLA ++ TC (ZC))) (CWE (TC (ZC) ++ TLA)) *
        (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLA)).hom ≫
          ((FVF).pairRange (cellLiftSide Y.M Y.O d true) (cellLiftSide Y.M Y.O d false) ⊗ₘ
            ((FEDagY).adjoint (JT) ≫ JT)) ≫ ((ExtF).appendIso (TC (ZC)) (TLA)).inv)).submatrix
          (CWE (TC (ZC) ++ TLA)) (CWE (TC (ZC) ++ TLA)) =
      (copyTransport Y ((Detectors.Alpha.AWords.dagger (FEDagY) (FObjY)).adjoint
        (Y.copyTestPass b (copyWordAt Y d (ZC).U)))).submatrix
        (CWE (TLA ++ TC (ZC))) (CWE (TC (ZC) ++ TLA)) := by
  have r := Y.testCentre_pair_realize b (cellLiftSide Y.M Y.O d true) (cellLiftSide Y.M Y.O d false)
  have pe := Y.famBoth_vac_pairRealPass_eq (.inr d.1) (.inl d.2) (TLA)
  have m₀ := (congrArg (copyTransportE Y)
    (r.trans (comp_split_iso ((ExtF).appendIso (TC (ZC)) (TLA)) _ _ _ _))).trans (copyTransportE_comp Y _ _)
  have m₁ := congrArg (fun t => copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLA)).hom ≫ t ≫
    ((ExtF).appendIso (TLA) (TC (ZC))).inv)) pe
  have m : copyTransport Y ((Detectors.Alpha.AWords.dagger (FEDagY) (FObjY)).adjoint
        (Y.copyTestPass b (copyWordAt Y d (ZC).U))) =
      copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLA)).hom ≫
        (FB).pairRealPass (.inr (.inr d.1)) (.inr (.inl d.2)) (TLA) ≫
          ((ExtF).appendIso (TLA) (TC (ZC))).inv) *
      copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLA)).hom ≫
          ((FVF).pairRange (cellLiftSide Y.M Y.O d true) (cellLiftSide Y.M Y.O d false) ⊗ₘ
            ((FEDagY).adjoint (JT) ≫ JT)) ≫ ((ExtF).appendIso (TC (ZC)) (TLA)).inv) := by
    kernel_exact m₀.trans (congrArg (· * _) m₁.symm)
  refine (Matrix.submatrix_mul_equiv _ _ _ _ _).trans ?_
  exact congrArg (fun M => Matrix.submatrix M _ _) m.symm

/-- **The realized total-zero pair of the test is the range of its strand in the realization word of the carried
square of the probe**: `realize P_DD = J^* J`. -/
theorem testCentre_cut_realize : (FAlphY).realize (Y.copyTestCut b).hom = (FEDagY).adjoint (JT) ≫ JT := by
  change (FEDagY).adjoint ((FAlphY).rincl (Y.copyTestWord b)) ≫ ((FEDagY).adjoint (Y.copyTestIncl b) ≫
    Y.copyTestIncl b) ≫ (FAlphY).rincl (Y.copyTestWord b) = _
  rw [(FEDagY).adjoint_comp]
  simp only [Category.assoc]
  kernel_refl

set_option maxHeartbeats 4000000 in
/-- **After the transported range of the vacuum pair of `d` beside the range of the test, the transported passage of
the realized word of the vacuum lifts of `d` through the realization word of the square of the probe is the
transported adjoint strand of the test through the word of the centre code carried to `d`** (Lemmas 15.16 and
15.17), in the comparison form `X R = K R`, read on the coordinates of the cell. -/
theorem testCentre_K (d : PositionPair S.outer Y.O) :
    (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLA)).hom ≫
        (FB).pairRealPass (.inr (.inr d.1)) (.inr (.inl d.2)) (TLA) ≫
          ((ExtF).appendIso (TLA) (TC (ZC))).inv)).submatrix
        (CWE (TLA ++ TC (ZC))) (CWE (TC (ZC) ++ TLA)) * (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLA)).hom ≫
      ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2)) ⊗ₘ ((FEDagY).adjoint (JT) ≫ JT)) ≫
        ((ExtF).appendIso (TC (ZC)) (TLA)).inv)).submatrix (CWE (TC (ZC) ++ TLA)) (CWE (TC (ZC) ++ TLA)) =
      (copyTransport Y ((Detectors.Alpha.AWords.dagger (FEDagY) (FObjY)).adjoint
        (Y.copyTestPass b (copyWordAt Y d (ZC).U)))).submatrix
        (CWE (TLA ++ TC (ZC))) (CWE (TC (ZC) ++ TLA)) * (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLA)).hom ≫
      ((FB).pairRange (.inr (.inr d.1)) (.inr (.inl d.2)) ⊗ₘ ((FEDagY).adjoint (JT) ≫ JT)) ≫
        ((ExtF).appendIso (TC (ZC)) (TLA)).inv)).submatrix (CWE (TC (ZC) ++ TLA)) (CWE (TC (ZC) ++ TLA)) := by
  have h := Y.testCentre_E Hz b d
  have hr := congrArg (fun r => Matrix.submatrix (copyTransportE Y (((ExtF).appendIso (TC (ZC)) (TLA)).hom ≫
      (r ⊗ₘ ((FEDagY).adjoint (JT) ≫ JT)) ≫ ((ExtF).appendIso (TC (ZC)) (TLA)).inv))
      (CWE (TC (ZC) ++ TLA)) (CWE (TC (ZC) ++ TLA)))
    (Y.famBoth_vac_pairRange_side d)
  have hi := Y.copyTransportE_idem _ (idem_tensor_absorb ((ExtF).appendIso (TC (ZC)) (TLA))
    ((FVF).pairRange (cellLiftSide Y.M Y.O d true) (cellLiftSide Y.M Y.O d false)) ((FEDagY).adjoint (JT) ≫ JT)
    ((FVF).pairRange_idem _ _) (range_idem (Y.testCentre_J_iso b))
    ((ExtF).appendIso (TC (ZC)) (TLA)).inv) (CWE (TC (ZC) ++ TLA))
  exact mul_idem_chain h hr hi rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
