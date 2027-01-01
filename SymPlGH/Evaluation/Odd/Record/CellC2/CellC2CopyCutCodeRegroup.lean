module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutStarStep
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutRangeStep
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutRegroupCancel
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The code part on the regrouped codes at the cell (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

* `RNatCell.listCodesIncl_cons_group`: the coordinates of the codes `t :: ts` are the regrouping step after the
  codes grouped by code (`regroupMat_cons`);
* `RNatCell.copyCut_codeStep_regroup`: **the code part after the later passage moved past the cell word of `t`, on
  the coordinates of the codes, is the code part without its last factor after the later passage beside the codes
  grouped by code** (`codeStep_regroup`): the later pairs passing the cell word of `t` cancel against the moved later
  passage and the regrouping.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.FExtY Notation.FSidesY Notation.FVacY Notation.FObjY
  Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.XC Notation.WT_WR_etc Notation.ZR_ZT Notation.UT_VR

section Hcode

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.ONEX_2 Notation.VTT_VRR_etc_2 Notation.WOf_VOf_etc Notation.TAILY Notation.PP Notation.SPW_LRP
  Notation.PIW Notation.EF_2 Notation.GK

open scoped Notation.CNS_AMRG_etc Notation.SIG Notation.VCS

set_option hygiene false in
local notation "CP0" => (((slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) (ts.length + 1))ᴴ ⊗ₖ
      (1 : Matrix WTT WTT ℂ)) *
    (((1 : Matrix XC XC ℂ) ⊗ₖ regroupStep Y N Sw t ts) *
      (openedCodePass Y N Sw eI x Q t ⊗ₖ (1 : Matrix (ZR × WR) (ZR × WR) ℂ)).submatrix
        (Equiv.prodAssoc XC (PP × WT) (ZR × WR)).symm (Equiv.prodAssoc (PP × WT) XC (ZR × WR)).symm *
      ((1 : Matrix (PP × WT) (PP × WT) ℂ) ⊗ₖ
        ((slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) ts.length) ⊗ₖ
          (1 : Matrix WR WR ℂ)).submatrix (Equiv.prodAssoc XC ZR WR).symm id)).submatrix
      (Equiv.prodAssoc XC ZT WTT) id)

set_option hygiene false in
local notation "GRP" => ((ofEquiv (eI t) ⊗ₖ regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts) *
  (emb t ⊗ₖ FrameChain.listEmb emb ts))

/-- The coordinates of the codes `t :: ts` are the regrouping step after the codes grouped by code. -/
theorem listCodesIncl_cons_group (t : N.τ) (ts : List N.τ) :
    listCodesIncl Y N Sw eI emb (t :: ts) =
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (regroupStep Y N Sw t ts * GRP)).submatrix
        (Equiv.prodAssoc _ _ _) id := by
  show ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI (t :: ts) *
    FrameChain.listEmb emb (t :: ts))).submatrix (Equiv.prodAssoc _ _ _) id = _
  rw [regroupMat_cons]
  exact congrArg (fun M => ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ M).submatrix (Equiv.prodAssoc _ _ _) id)
    (Matrix.mul_assoc _ _ _)

end Hcode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
