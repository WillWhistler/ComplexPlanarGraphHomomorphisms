module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutHcode
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandDrop
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The step of the star form at `t :: ts` from the step at the first code (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

* `absorb_of_factor` (matrix algebra): a factor absorbed by a product is absorbed by the product after any matrix;
* `RNatCell.copyCut_tailAbsorb`: **the transported identity of the later words is absorbed by the transported
  passage through the cell word of `t` after the tail of the cut** (`hE` of `copyCut_hcode_of_step`), from the
  absorption of that identity by the transported copy (`copyTransport_strandAdj_cons_absorb`) and the tail of the cut
  (`copyCut_tail`);
* `RNatCell.copyCutStar_cons_of_step`: **the star form at `t :: ts` from the star form at `ts` and the step at the
  first code** (`copyCut_hcode_of_step`, `copyCutStar_cons`).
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

/-- A factor absorbed by a product is absorbed by the product after any matrix. -/
theorem absorb_of_factor {A B Cc D : Type} [Fintype A] [Fintype B] [Fintype Cc]
    (E : Matrix A A ℂ) (G : Matrix A B ℂ) (Th : Matrix B Cc ℂ) (M : Matrix Cc D ℂ) (Tl : Matrix B D ℂ)
    (hA : E * G * Th = G * Th) (hT : Th * M = Tl) : E * (G * Tl) = G * Tl := by
  rw [← hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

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

/-- **The transported identity of the later words is absorbed by the transported passage through the cell word of
`t` after the tail of the cut** (`hE` of `copyCut_hcode_of_step`), given the star form at `ts` and the later pairs. -/
theorem strandCopyCut_tailAbsorb {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    (hadj : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ) (htens : CopyPassesTensor Y (Z := Z) p)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (IH : STARA[ts, (fun i => cs i.succ)]) :
    EFA * (GKA * (TAILA)) = GKA * (TAILA) := by
  have hR := strandCopyCut_tailRange Y N Sw eI emb e t ts cs
  obtain ⟨Ψ, hΨ⟩ := hR
  have hT := strandCopyCut_tail Y N Sw eI emb e Z eZ p κ hadj Q t ts cs Ψ IH hΨ
  have hA := strandCopyTransport_strandAdj_cons_absorb Y Z p κ hadj htens (UT) (VR) eZ (copyBaseEquiv Y (cs 0) (Sw t))
    (pairsEquiv Y N Sw ts (fun i => cs i.succ))
  exact absorb_of_factor _ _ _ _ _ hA hT

/-- **The step of the star form from `ts` to `t :: ts` from the step at the first code** (Lemma 15.17): the merge of
all the pairs after the code part, on the later passage moved past the cell word of `t`, is the transported passage
through the cell word of `t` after the merge (`hstep`). -/
theorem strandCopyCutStar_cons_of_step {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z)
    (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    (hadj : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ) (htens : CopyPassesTensor Y (Z := Z) p)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (hstep : AMRGA * (OGNA * (LATERA * VSHA)) = (GKA).submatrix SIGA id * (AMRGA * (LATERA * VSHA)))
    (IH : STARA[ts, (fun i => cs i.succ)]) :
    STARA[(t :: ts), cs] :=
  strandCopyCutStar_cons Y N Sw eI emb e Z eZ p κ hadj htens Q t ts cs
    (strandCopyCut_hcode_of_step Y N Sw eI emb e Z eZ p Q t ts cs hstep (strandCopyCut_tailAbsorb Y N Sw eI emb e Z eZ p κ hadj htens Q t ts cs IH)) IH

/-- **The transported identity of the later words is absorbed by the transported passage through the cell word of
`t` after the tail of the cut** (`hE` of `copyCut_hcode_of_step`), given the star form at `ts` and the later pairs. -/
theorem copyCut_tailAbsorb (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (IH : STAR[ts, (fun i => cs i.succ)]) :
    EF * (GK * (TAILY)) = GK * (TAILY) := by
  kernel_exact strandCopyCut_tailAbsorb Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x)
    (copyStrandPassFAdj Y x) (copyTransport_strandAdj Y x) (fun U U' => copyStrandPassF_tensor Y x U U') Q t ts cs IH

/-- **The step of the star form from `ts` to `t :: ts` from the step at the first code** (Lemma 15.17): the merge of
all the pairs after the code part, on the later passage moved past the cell word of `t`, is the transported passage
through the cell word of `t` after the merge (`hstep`). -/
theorem copyCutStar_cons_of_step (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (hstep : AMRG * (OGN * (LATER * VSH)) = (GK).submatrix SIG id * (AMRG * (LATER * VSH)))
    (IH : STAR[ts, (fun i => cs i.succ)]) :
    STAR[(t :: ts), cs] :=
  copyCutStar_cons Y N Sw eI emb x Q t ts cs
    (copyCut_hcode_of_step Y N Sw eI emb x Q t ts cs hstep (copyCut_tailAbsorb Y N Sw eI emb x Q t ts cs IH)) IH

end Hcode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
