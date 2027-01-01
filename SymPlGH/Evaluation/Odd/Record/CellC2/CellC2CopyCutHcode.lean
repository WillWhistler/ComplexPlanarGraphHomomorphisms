module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutRelSplit
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The code factor of the step of the star form at `t :: ts` (Lemmas 15.17 and 13.19)

Lemma 15.17 (the copies over the position pairs, each with its passage; the merges made one pair
at a time), Lemma 13.19.

* `eq_of_submatrix_surj`: matrices agreeing after a surjective reindexing of the rows agree;
* `RNatCell.copyCut_hcode_of_step`: **the code factor `hcode` of `copyCutStar_cons`** from the step at the first code
  (`hstep`: the merge of all the pairs after the code part, on the later passage moved past the cell word of `t`, is
  the transported passage through the cell word of `t` after the merge) and the absorption `hE` of the transported
  identity of the later words. The left side of `hcode` splits at the code part (`lhsSplit_algebra`,
  `listRelPass_cons_split`) and the tail of the cut is the merge after the later passage (`copyCutTail_merge`).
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

/-- Matrices agreeing after a surjective reindexing of the rows agree. -/
theorem eq_of_submatrix_surj {A D B : Type} (M M' : Matrix A B ℂ) (f : D → A) (hf : Function.Surjective f)
    (h : M.submatrix f id = M'.submatrix f id) : M = M' := by
  ext i j
  obtain ⟨d, rfl⟩ := hf i
  exact congrFun (congrFun h d) j

/-- A product read on reindexed rows is the left factor read on them. -/
theorem mul_submatrix_rows {A B Cc D : Type} [Fintype B] (M : Matrix A B ℂ) (f : D → A) (N : Matrix B Cc ℂ) :
    (M * N).submatrix f id = M.submatrix f id * N := by
  ext i j
  simp [Matrix.mul_apply]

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

open scoped Notation.CNS_AMRG_etc Notation.SIG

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

set_option hygiene false in
local notation "AMRGA" => ((mergeCoordOn S.outer Y.O (ts.length + 1) cs)ᴴ ⊗ₖ
  (1 : Matrix (WT × (XCA × WR)) (WT × (XCA × WR)) ℂ))

set_option hygiene false in
local notation "LATERA" => ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((1 : Matrix (S.outer.X false × S.outer.X true)
    (S.outer.X false × S.outer.X true) ℂ) ⊗ₖ ltensorMat (SPW) (LRPA))).submatrix
  (fun r : (Fin Y.O.k × ZT) × (WT × (XCA × WR)) => (r.1.1, (((CNS).symm r.1.2).1, (((CNS).symm r.1.2).2, r.2))))
  (fun r : (Fin Y.O.k × ZT) × (WT × (WR × XCA)) => (r.1.1, (((CNS).symm r.1.2).1, (((CNS).symm r.1.2).2, r.2))))

set_option hygiene false in
local notation "OGNA" => ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ strandCodePartPass Y N Sw eI A Q t ts).submatrix
  (fun r : (Fin Y.O.k × ZT) × (WT × (XCA × WR)) => (r.1.1, ((r.1.2, r.2.2.1), (r.2.1, r.2.2.2))))
  (fun r : (Fin Y.O.k × ZT) × (WT × (XCA × WR)) => (r.1.1, (((CNS).symm r.1.2).1, (((CNS).symm r.1.2).2, r.2))))

set_option hygiene false in
local notation "VSHA" => (VTA).submatrix
  (fun r : (Fin Y.O.k × ZT) × (WT × (WR × XCA)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id

set_option hygiene false in
local notation "SIGA" => (fun r : Fin Y.O.k × (WT × (XCA × WR)) => ((r.1, (r.2.2.1, (r.2.1, r.2.2.2))) :
  Fin Y.O.k × (XCA × WTT)))

/-- **The code factor of the step of the star form at `t :: ts`** (Lemma 15.17): `hcode` of `copyCutStar_cons` from
the step at the first code `hstep` (the merge of all the pairs after the code part, on the later passage moved past
the cell word of `t`, is the transported passage `GKA` through the cell word of `t` after the merge) and the absorption
`hE` of the transported identity `EFA` of the later words. -/
theorem strandCopyCut_hcode_of_step {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (hstep : AMRGA * (OGNA * (LATERA * VSHA)) = (GKA).submatrix SIGA id * (AMRGA * (LATERA * VSHA)))
    (hE : EFA * (GKA * (TAILA)) = GKA * (TAILA)) :
    (((mergeCoordOn S.outer Y.O (ts.length + 1) cs)ᴴ ⊗ₖ ONEA) ⊗ₖ (1 : Matrix WTT WTT ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ strandListRelPass Y N Sw eI A Q (t :: ts)).submatrix relRows relCols *
        (VTA) = EFA * GKA * (TAILA) := by
  have hRel := strandListRelPass_cons_split Y N Sw eI A Q t ts
  have hL := lhsSplit_algebra (T := Fin Y.O.k) (CNS) (mergeCoordOn S.outer Y.O (ts.length + 1) cs)
    (strandCodePartPass Y N Sw eI A Q t ts) (ltensorMat (SPW) (LRPA)) (strandListRelPass Y N Sw eI A Q (t :: ts)) (VTA) hRel
  have hT := strandCopyCutTail_merge Y N Sw eI emb e Q t ts cs
  refine Eq.trans ?_ (hE.symm.trans (Matrix.mul_assoc _ _ _).symm)
  refine eq_of_submatrix_surj _ _ SIGA (fun r => ⟨(r.1, (r.2.2.1, (r.2.1, r.2.2.2))), rfl⟩) ?_
  refine hL.trans (hstep.trans (Eq.trans ?_ (mul_submatrix_rows _ _ _).symm))
  exact congrArg (HMul.hMul _) hT.symm

/-- **The code factor of the step of the star form at `t :: ts`** (Lemma 15.17): `hcode` of `copyCutStar_cons` from
the step at the first code `hstep` (the merge of all the pairs after the code part, on the later passage moved past
the cell word of `t`, is the transported passage `GK` through the cell word of `t` after the merge) and the absorption
`hE` of the transported identity `EF` of the later words. -/
theorem copyCut_hcode_of_step (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (hstep : AMRG * (OGN * (LATER * VSH)) = (GK).submatrix SIG id * (AMRG * (LATER * VSH)))
    (hE : EF * (GK * (TAILY)) = GK * (TAILY)) :
    (((mergeCoordOn S.outer Y.O (ts.length + 1) cs)ᴴ ⊗ₖ ONEX) ⊗ₖ (1 : Matrix WTT WTT ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm id *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ listRelPass Y N Sw eI x Q (t :: ts)).submatrix relRows relCols *
        (VTT) = EF * GK * (TAILY) := by
  kernel_exact strandCopyCut_hcode_of_step Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x)
    Q t ts cs hstep hE

end Hcode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
