module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStepOneGradeSq
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation


/-!
# The slot conjugate at a position pair of the transported passage of the lift word of the grade code, on the range
of the total-zero lifts (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

* `stepOne_grade_K`: **after the transported range of the total-zero lifts of `d` beside the range of the vacuum lift
  `x`, the transported pair passage at `d` is the transported adjoint passage of the strand of `x` through the word
  of the grade code carried to `d`**.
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
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger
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
open scoped Notation.FEDagY

without_info_trees
open scoped Notation.FVF

without_info_trees
open scoped Notation.TX

without_info_trees
open scoped Notation.uX

without_info_trees
open scoped Notation.symmB_2


without_info_trees
open scoped Notation.FixB

without_info_trees
open scoped Notation.HutB

without_info_trees
open scoped Notation.LawB


without_info_trees
open scoped Notation.FEWY


without_info_trees
open scoped Notation.FBWY


without_info_trees
open scoped Notation.WSX

without_info_trees
open scoped Notation.AB

without_info_trees
open scoped Notation.SqRd

without_info_trees
open scoped Notation.PiZ

without_info_trees
open scoped Notation.GWd

without_info_trees
open scoped Notation.K0

without_info_trees
open scoped Notation.XK

without_info_trees
open scoped Notation.IX

without_info_trees
open scoped Notation.KZ_2

without_info_trees
open scoped Notation.JZ

without_info_trees
open scoped Notation.RsZ

set_option maxHeartbeats 4000000 in
/-- **The transported passage of the realized word of the total-zero lifts of `d` through the realization word of
`x`, after the transported range of the total-zero lifts of `d` beside the range of `x`, is the transported adjoint
passage of the strand of `x` through the word of the grade code carried to `d`, followed by the transported range of
the lifts** (Lemmas 15.16 and 15.17), read on the coordinates of the cell. -/
theorem stepOne_grade_K (d : PositionPair S.outer Y.O) (x : Bool)
    (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) :
    (copyTransportE Y (((ExtF).appendIso (TC (GC)) (TL (WSX))).hom ≫
        (FB).pairRealPass (.inl (.inr d.1)) (.inl (.inl d.2)) (TL (WSX)) ≫
          ((ExtF).appendIso (TL (WSX)) (TC (GC))).inv)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TL (WSX) ++ TC (GC))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (GC) ++ TL (WSX)))) *
        (copyTransportE Y (((ExtF).appendIso (TC (GC)) (TL (WSX))).hom ≫
          ((PiZ) ⊗ₘ ((FEDagY).adjoint (uX x) ≫ uX x)) ≫ ((ExtF).appendIso (TC (GC)) (TL (WSX))).inv)).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (GC) ++ TL (WSX))))
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (GC) ++ TL (WSX)))) =
      (copyTransport Y (copyStrandPassFAdj Y x (copyWordAt Y d (GC).U))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TL (WSX) ++ TC (GC))))
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (GC) ++ TL (WSX)))) *
        (copyTransportE Y (((ExtF).appendIso (TC (GC)) (TL (WSX))).hom ≫
          ((PiZ) ⊗ₘ ((FEDagY).adjoint (uX x) ≫ uX x)) ≫ ((ExtF).appendIso (TC (GC)) (TL (WSX))).inv)).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (GC) ++ TL (WSX))))
          ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (GC) ++ TL (WSX)))) := by
  have h := pairRealPass_cut_of_sub (D := ExtF) (S := SidesF) (side := Sum.elim id id)
    (fun k => ((FRealF) k).toReal) (fun k => ((FRealF) k).retract) (BothF) (fun k => ((FRealF) k).unit_retract)
    (FixB) (HutB) (LawB) (symmB) (.inl (.inr d.1)) (.inl (.inl d.2)) (XK) (SqRd) ((FAlphY).rincl_iso (GWd))
    (JZ) (Y.grade_sq_factor_L d)
    (sqLiftRange_rule (FExtY) ((FUnitY) (.inr d.1)).toReal.incl ((FUnitY) (.inl d.2)).toReal.incl
    ((LiftF) (.inr d.1)).incl ((LiftF) (.inl d.2)).incl ((LiftF) (.inr d.1)).incl_iso ((LiftF) (.inl d.2)).incl_iso
    ((FAlphY).rincl_iso (GWd)) ((FAlphY).rincl_actual (GWd)) ((LiftF) (.inr d.1)).incl_actual
    ((LiftF) (.inl d.2)).incl_actual
    (fun _ hM t ht => famVacLift_projRule Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (cellPair₀ Y) Y.lxfer (K0) hM t ht))
  have h2 := h.trans (congrArg (fun t => _ ≫ t) (Y.grade_strand_adj_code d x Hd))
  kernel_exact Y.copyTransportE_cut _ _ _ h2
    ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TL (WSX) ++ TC (GC))))
    ((Equiv.refl (Fin Y.O.k)).prodCongr (Y.copyWireEquiv (TC (GC) ++ TL (WSX))))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
