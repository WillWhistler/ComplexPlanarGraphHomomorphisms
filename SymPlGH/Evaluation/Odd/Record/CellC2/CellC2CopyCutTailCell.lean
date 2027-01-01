module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutStarCons
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutTailMatch
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutFrameCancel
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The tail of the cut at the cell as the merge of all the pairs after the later passage (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

* `RNatCell.copyCutTail_merge`: **the right side of `copyCut_tail` at `t :: ts`, `cs` is the adjoint merge of all
  the pairs after the relative passage through `ts` moved past the cell word of `t` by the later pairs**, beside the
  first pair, on the realized projection (`ltensorMat_frame_cancel`, `adjoinedPass_eq_successive`, `mergeCoordOn_succ`,
  `tailMatch_algebra`).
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

section TailCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.ONEX_2 Notation.VTT_VRR_etc_2 Notation.WOf_VOf_etc Notation.TAILY Notation.SPW_LRP

open scoped Notation.LObjY

set_option hygiene false in
local notation "XCA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "ONEA" => (1 : Matrix XCA XCA ℂ)

set_option hygiene false in
local notation "VRA" => strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)

set_option hygiene false in
local notation "VTA" => strandListPresentProj Y N Sw e (t :: ts) * (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEA)

set_option hygiene false in
local notation "RHOA" => ((Equiv.refl (Fin Y.O.k × ZR)).prodCongr ((Equiv.prodAssoc WT WR XCA).symm.trans
  ((Equiv.refl WTT).symm.prodCongr (Equiv.refl XCA)))).trans (Equiv.prodAssoc (Fin Y.O.k × ZR) WTT XCA).symm

set_option hygiene false in
local notation "TAILA" => ((MR)ᴴ ⊗ₖ (1 : Matrix (WT × (XCA × WR)) (WT × (XCA × WR)) ℂ)) *
  (ltensorMat (AT) ((((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ strandListRelPass Y N Sw eI A Q ts).submatrix
      relRows relCols).submatrix (Equiv.prodAssoc (Fin Y.O.k × ZR) XCA WR).symm
      (Equiv.prodAssoc (Fin Y.O.k × ZR) WR XCA).symm) *
    (((((ST) ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ ONEA) * (VTA)).submatrix (RHOA) id))

set_option hygiene false in
local notation "LRPA" => (strandListRelPass Y N Sw eI A Q ts).submatrix (Equiv.prodAssoc ZR XCA WR).symm
  (Equiv.prodAssoc ZR WR XCA).symm

/-- **The tail of the cut of a strand at `t :: ts` is the merge of all the pairs after the later passage moved past the cell word
of `t`** (Lemmas 15.17 and 13.19). -/
theorem strandCopyCutTail_merge {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O) :
    TAILA = ((mergeCoordOn S.outer Y.O (ts.length + 1) cs)ᴴ ⊗ₖ (1 : Matrix (WT × (XCA × WR)) (WT × (XCA × WR)) ℂ)) *
      (((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((1 : Matrix (S.outer.X false × S.outer.X true)
          (S.outer.X false × S.outer.X true) ℂ) ⊗ₖ ltensorMat (SPW) (LRPA))).submatrix
          (fun r : (Fin Y.O.k × ZT) × (WT × (XCA × WR)) =>
            (r.1.1, (((Fin.consEquiv fun _ => S.outer.X false × S.outer.X true).symm r.1.2).1,
              (((Fin.consEquiv fun _ => S.outer.X false × S.outer.X true).symm r.1.2).2, r.2))))
          (fun r : (Fin Y.O.k × ZT) × (WT × (WR × XCA)) =>
            (r.1.1, (((Fin.consEquiv fun _ => S.outer.X false × S.outer.X true).symm r.1.2).1,
              (((Fin.consEquiv fun _ => S.outer.X false × S.outer.X true).symm r.1.2).2, r.2)))) *
        (VTA).submatrix (fun r : (Fin Y.O.k × ZT) × (WT × (WR × XCA)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id) := by
  have hA := adjoinedPass_eq_successive S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length
  have hFC := ltensorMat_frame_cancel
    (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) Y.O.sort Y.O.res.ι)
    (compPass_old_unitary S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) (Sw t)))).1 (SPW) (LRPA)
  have hm := mergeCoordOn_succ S.outer Y.O ts.length cs
  have hT := tailMatch_algebra (Fin.consEquiv fun _ => S.outer.X false × S.outer.X true)
    (stepOne S.outer Y.O (cs 0)) (ST) (MR) (ltensorMat (SPW) (LRPA)) (VTA)
    (fun a f b g => stepCoord_apply_spectators S.outer Y.O ts.length (cs 0) a f b g)
  rw [hm]
  refine Eq.trans ?_ hT.symm
  rw [hA]
  exact congrArg (fun M => ((MR)ᴴ ⊗ₖ (1 : Matrix (WT × (XCA × WR)) (WT × (XCA × WR)) ℂ)) *
    (M * (((((ST) ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ ONEA) * (VTA)).submatrix (RHOA) id))) hFC

/-- **The tail of the cut at `t :: ts` is the merge of all the pairs after the later passage moved past the cell word
of `t`** (Lemmas 15.17 and 13.19). -/
theorem copyCutTail_merge (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O) :
    TAILY = ((mergeCoordOn S.outer Y.O (ts.length + 1) cs)ᴴ ⊗ₖ (1 : Matrix (WT × (XC × WR)) (WT × (XC × WR)) ℂ)) *
      (((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((1 : Matrix (S.outer.X false × S.outer.X true)
          (S.outer.X false × S.outer.X true) ℂ) ⊗ₖ ltensorMat (SPW) (LRP))).submatrix
          (fun r : (Fin Y.O.k × ZT) × (WT × (XC × WR)) =>
            (r.1.1, (((Fin.consEquiv fun _ => S.outer.X false × S.outer.X true).symm r.1.2).1,
              (((Fin.consEquiv fun _ => S.outer.X false × S.outer.X true).symm r.1.2).2, r.2))))
          (fun r : (Fin Y.O.k × ZT) × (WT × (WR × XC)) =>
            (r.1.1, (((Fin.consEquiv fun _ => S.outer.X false × S.outer.X true).symm r.1.2).1,
              (((Fin.consEquiv fun _ => S.outer.X false × S.outer.X true).symm r.1.2).2, r.2)))) *
        (VTT).submatrix (fun r : (Fin Y.O.k × ZT) × (WT × (WR × XC)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id) := by
  kernel_exact strandCopyCutTail_merge Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) Q t ts cs

end TailCell

end RNatCell

end SymPlGH.Evaluation.Odd.Record
