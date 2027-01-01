module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandCodeLift
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The transported identity of the lift moved past a code word, in the chart of all the shores (Lemma 15.17)

See Lemma 15.17.

* `tdw_copy`: the transported identity of the lift moved past the code word at a position pair is the transport, in
  the chart of all the shores, of the identity of the word beside the realized range of the lift, read on the
  coordinates of the code beside the lift.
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

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY Notation.LObjY Notation.CTY Notation.FBWY Notation.BWY Notation.FWAY Notation.WAY
  Notation.UcY Notation.FmY Notation.ULY Notation.BTY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.StrandY_2 Notation.FFamY Notation.CFamY Notation.KX Notation.EF Notation.EC Notation.crWord
  Notation.crLetter Notation.LFX Notation.QFX Notation.LCX Notation.QCX Notation.PFL

section CodeLift

variable (x : Bool) (d : PositionPair S.outer Y.O) (w : Detectors.Alpha.AWords (LObjY))

open scoped Notation.UD_WD_etc Notation.XC Notation.PJX_TDW

set_option maxHeartbeats 1600000 in
/-- **The transported identity of the lift moved past the code word is the transport, in the chart of all the
shores, of the identity of the word beside the realized range of the lift**, read on the coordinates of the code
beside the lift. -/
theorem tdw_copy :
    (copyTransportE Y (((FExtY).appendIso ((FAlphY).rword UD) ((FAlphY).word (LFX[x]))).hom ≫
      (𝟙 ((FExtY).wordObj ((FAlphY).rword UD)) ⊗ₘ (PJX)) ≫
      ((FExtY).appendIso ((FAlphY).rword UD) ((FAlphY).word (LFX[x]))).inv)).submatrix (COLSD) (COLSD) = TDW := by
  have e4 := copyTransportE_appendIso_tensorHom Y (𝟙 ((FExtY).wordObj ((FAlphY).rword UD)))
    ((PJX))
  have e5 : copyTransportE Y (𝟙 ((FExtY).wordObj ((FAlphY).rword UD))) = 1 :=
    copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y _)
  have e6 : copyTransportE Y ((PJX)) =
      copyTransport Y (𝟙 (copyLiftLetter Y x)) :=
    (congrArg (copyTransportE Y) ((FAlphY).realize_id (FreeMonoidalCategory.of (LFX[x])))).symm
  have e7 : Fine.rtensor ((FBWY) ((FExtY).wordObj ((FAlphY).word (LFX[x]))))
      (copyTransportE Y (𝟙 ((FExtY).wordObj ((FAlphY).rword UD)))) = 1 :=
    (congrArg (Fine.rtensor ((FBWY) ((FExtY).wordObj ((FAlphY).word (LFX[x]))))) e5).trans
      ((Fine.rtensor_eq_rtensorMat _ _).trans Fine.rtensorMat_one)
  have hL := ltensor_eq_ltensorMat Y ((FBWY) ((FExtY).wordObj ((FAlphY).rword UD)))
    (copyTransportE Y ((PJX)))
  have k := congrArg (fun M => M.submatrix (RHOD) (RHOD)) (e4.trans ((congrArg (fun M =>
    Fine.ltensor Y.O.res (PcY) ((FBWY) ((FExtY).wordObj ((FAlphY).rword UD)))
      (copyTransportE Y ((PJX))) * M) e7).trans
    ((Matrix.mul_one _).trans (hL.trans (congrArg (ltensorMat (S.outer.compPass (Fine.wordCar (PcY)
      ((FBWY) ((FExtY).wordObj ((FAlphY).rword UD)))) Y.O.sort Y.O.res.ι)) e6)))))
  have k1 := (Matrix.submatrix_submatrix _ _ _ _ _).symm.trans k
  have hf : (⇑(COLSD)) = (Prod.map id ((FWAY) ((FAlphY).rword UD) ((FAlphY).word (LFX[x]))).symm) ∘ ⇑(RHOD) :=
    funext fun _ => rfl
  exact (congrArg₂ (fun r c => (copyTransportE Y (((FExtY).appendIso ((FAlphY).rword UD)
    ((FAlphY).word (LFX[x]))).hom ≫ (𝟙 ((FExtY).wordObj ((FAlphY).rword UD)) ⊗ₘ
      (PJX)) ≫ ((FExtY).appendIso ((FAlphY).rword UD)
        ((FAlphY).word (LFX[x]))).inv)).submatrix r c) hf hf).trans k1

end CodeLift

end RNatCell

end SymPlGH.Evaluation.Odd.Record
