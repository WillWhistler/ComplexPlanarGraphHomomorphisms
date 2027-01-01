module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutStarInd
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutRange
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The step of the star form of the cut from `ts` to `t :: ts` (Lemmas 15.17 and 13.19)

Lemma 15.17 (the copies over the position pairs, each with its passage; the merges made one pair
at a time), Lemma 13.19 (the passage through a word is the successive passage through its letters).

* `RNatCell.copyCutStar_cons`: **the star form at `t :: ts`, `cs` from the star form at `ts` and the later pairs**
  (the premise `hcons` of `copyCutStar_all`), given the code factor `hcode`: the merge after the passage of the lift
  relative to the pairs through `t :: ts`, on the realized projection, is the transported identity of the later
  words after the transported passage through the cell word of `t` beside the later words, after the tail of the cut
  (`copyCut_tail`). The transported copy at `t :: ts` splits into these three factors (`cutK_cons`,
  `copyTransport_strandAdj_cons`), and the tail is the third factor after the merge (`copyCut_tail` with its range
  condition `copyCut_tailRange`).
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

section StarCons

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.ONEX_2 Notation.VTT_VRR_etc_2 Notation.WOf_VOf_etc Notation.EF_2 Notation.GK Notation.TAILY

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
local notation "VOfA[" us "]" => strandListPresentProj Y N Sw e us * (listCodesIncl Y N Sw eI emb us ⊗ₖ ONEA)

set_option hygiene false in
local notation "KOfA[" us ", " ds "]" => (copyTransport Y (κ (copyCellWord Y Sw (codesAtPairs Y N us ds)))).submatrix
  (copyRowsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N us ds)) eZ (pairsEquiv Y N Sw us ds))
  (copyColsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N us ds)) eZ (pairsEquiv Y N Sw us ds))

set_option hygiene false in
local notation "STARA[" us ", " ds "]" =>
  (((mergeCoordOn S.outer Y.O (List.length us) ds)ᴴ ⊗ₖ ONEA) ⊗ₖ (1 : Matrix WOf[us] WOf[us] ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm id *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ strandListRelPass Y N Sw eI A Q us).submatrix relRows relCols *
      (VOfA[us]) =
    KOfA[us, ds] * ((((mergeCoordOn S.outer Y.O (List.length us) ds) ⊗ₖ (1 : Matrix WOf[us] WOf[us] ℂ))ᴴ ⊗ₖ ONEA) *
      (VOfA[us]))

set_option hygiene false in
local notation "EFA" => ((((ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) (Z ⊗ UT))) Y.O.sort
    Y.O.res.ι) ((FCTY) (@CategoryStruct.id (Detectors.Alpha.AWords (FObjY)) _ (VR)))).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
        ((copyAppendEquiv Y Z UT).symm.prodCongr (Equiv.refl FYw[VR]))))
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.prodAssoc _ _ _).symm.trans
        ((copyAppendEquiv Y Z UT).symm.prodCongr (Equiv.refl FYw[VR]))))).submatrix
    (strandConsSplitL Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t)) (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
    (strandConsSplitL Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t)) (pairsEquiv Y N Sw ts (fun i => cs i.succ))))ᴴ)

set_option hygiene false in
local notation "GKA" => ((((rtensorMat (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
    (p UT)) FYw[VR]).submatrix
      ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
      ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)).submatrix
    (strandConsSplitM Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t)) (pairsEquiv Y N Sw ts (fun i => cs i.succ)))
    (strandConsSplitL Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t)) (pairsEquiv Y N Sw ts (fun i => cs i.succ))))ᴴ)

/-- **The step of the star form of the cut of a strand from `ts` to `t :: ts`** (Lemma 15.17): from the star form at
`ts` and the later pairs `cs ∘ succ`, and the code factor `hcode` (the merge after the relative passage through
`t :: ts` on the realized cut is the transported identity of the later words `EFA` after the transported passage
`GKA` through the cell word of `t`, after the tail of the cut). -/
theorem strandCopyCutStar_cons {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    (hadj : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ) (htens : CopyPassesTensor Y (Z := Z) p)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t) (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (hcode : (((mergeCoordOn S.outer Y.O (ts.length + 1) cs)ᴴ ⊗ₖ ONEA) ⊗ₖ (1 : Matrix WTT WTT ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ strandListRelPass Y N Sw eI A Q (t :: ts)).submatrix relRows relCols *
        (VTA) = EFA * GKA * (TAILA))
    (IH : STARA[ts, (fun i => cs i.succ)]) :
    STARA[(t :: ts), cs] := by
  obtain ⟨Ψ, hΨ⟩ := strandCopyCut_tailRange Y N Sw eI emb e t ts cs
  have hT := strandCopyCut_tail Y N Sw eI emb e Z eZ p κ hadj Q t ts cs Ψ IH hΨ
  have hK := strandCutK_cons Y N Sw A Z eZ κ t ts cs
  have hS := strandCopyTransport_strandAdj_cons Y Z p κ hadj htens (UT) (VR) eZ (copyBaseEquiv Y (cs 0) (Sw t))
    (pairsEquiv Y N Sw ts (fun i => cs i.succ))
  have hKS := hK.trans hS
  have h1 := congrArg (fun M => EFA * GKA * M) hT
  have h2 := congrArg (fun M => M * ((((mergeCoordOn S.outer Y.O (ts.length + 1) cs ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ
    ONEA) * (VTA)))) hKS
  have h3 := hcode.trans (h1.symm.trans ((Matrix.mul_assoc _ _ _).symm.trans h2.symm))
  exact h3

/-- **The step of the star form from `ts` to `t :: ts`** (Lemma 15.17): from the star form at `ts` and the later pairs
`cs ∘ succ`, and the code factor `hcode` (the merge after the relative passage through `t :: ts` on the realized
projection is the transported identity of the later words `EF` after the transported passage `GK` through the cell
word of `t`, after the tail of the cut). -/
theorem copyCutStar_cons (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (hcode : (((mergeCoordOn S.outer Y.O (ts.length + 1) cs)ᴴ ⊗ₖ ONEX) ⊗ₖ (1 : Matrix WTT WTT ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ listRelPass Y N Sw eI x Q (t :: ts)).submatrix relRows relCols *
        (VTT) = EF * GK * (TAILY))
    (IH : STAR[ts, (fun i => cs i.succ)]) :
    STAR[(t :: ts), cs] := by
  kernel_exact strandCopyCutStar_cons Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (copyStrandPassF Y x) (copyStrandPassFAdj Y x) (copyTransport_strandAdj Y x)
    (fun U U' => copyStrandPassF_tensor Y x U U') Q t ts cs hcode IH

end StarCons

end RNatCell

end SymPlGH.Evaluation.Odd.Record
