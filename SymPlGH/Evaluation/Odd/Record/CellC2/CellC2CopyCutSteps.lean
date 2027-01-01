module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutStarStep
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutStarInd
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutStarNil
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cell-level cut at every list of codes from the step at the first code (Lemma 15.17)

Lemma 15.17 (the merges made one pair at a time), Lemma 13.19.

* `RNatCell.cutCell_all_of_steps`: **the cell-level cut at every list of codes and every list of pairs** (the binder
  `HL` of `cellC2SL_of_cut`) from the step at the first code, given the star form at the later codes.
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

open scoped Notation.CNS_AMRG_etc Notation.SIG

open scoped Notation.LObjY Notation.CTY

set_option hygiene false in
local notation "XA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "ONEA" => (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)

set_option hygiene false in
local notation "VRRA" => strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)

set_option hygiene false in
local notation "VTTA" => strandListPresentProj Y N Sw e (t :: ts) * (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEA)

set_option hygiene false in
local notation "RHOYA" => ((Equiv.refl (Fin Y.O.k × ZR)).prodCongr ((Equiv.prodAssoc WT WR XA).symm.trans
  ((Equiv.refl WTT).symm.prodCongr (Equiv.refl XA)))).trans (Equiv.prodAssoc (Fin Y.O.k × ZR) WTT XA).symm

set_option hygiene false in
local notation "LRPA" => (strandListRelPass Y N Sw eI (A := A) Q ts).submatrix (Equiv.prodAssoc ZR XA WR).symm
  (Equiv.prodAssoc ZR WR XA).symm

set_option hygiene false in
local notation "AMRGA" => ((mergeCoordOn S.outer Y.O (ts.length + 1) cs)ᴴ ⊗ₖ
  (1 : Matrix (WT × (XA × WR)) (WT × (XA × WR)) ℂ))

set_option hygiene false in
local notation "LATERA" => ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ((1 : Matrix (S.outer.X false × S.outer.X true)
    (S.outer.X false × S.outer.X true) ℂ) ⊗ₖ ltensorMat (SPW) (LRPA))).submatrix
  (fun r : (Fin Y.O.k × ZT) × (WT × (XA × WR)) => (r.1.1, (((CNS).symm r.1.2).1, (((CNS).symm r.1.2).2, r.2))))
  (fun r : (Fin Y.O.k × ZT) × (WT × (WR × XA)) => (r.1.1, (((CNS).symm r.1.2).1, (((CNS).symm r.1.2).2, r.2))))

set_option hygiene false in
local notation "OGNA" => ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
    strandCodePartPass Y N Sw eI (A := A) Q t ts).submatrix
  (fun r : (Fin Y.O.k × ZT) × (WT × (XA × WR)) => (r.1.1, ((r.1.2, r.2.2.1), (r.2.1, r.2.2.2))))
  (fun r : (Fin Y.O.k × ZT) × (WT × (XA × WR)) => (r.1.1, (((CNS).symm r.1.2).1, (((CNS).symm r.1.2).2, r.2))))

set_option hygiene false in
local notation "VSHA" => (VTTA).submatrix
  (fun r : (Fin Y.O.k × ZT) × (WT × (WR × XA)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id

set_option hygiene false in
local notation "SIGA" => (fun r : Fin Y.O.k × (WT × (XA × WR)) => ((r.1, (r.2.2.1, (r.2.1, r.2.2.2))) :
  Fin Y.O.k × (XA × WTT)))

set_option hygiene false in
local notation "VCSA" => ((listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEA)).submatrix
  (fun r : (Fin Y.O.k × ZT) × (WT × (WR × XA)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id

set_option hygiene false in
local notation "E0TA" => ((ofEquiv (eI t) * emb t) ⊗ₖ ONEA)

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
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ strandListRelPass Y N Sw eI (A := A) Q us).submatrix relRows relCols *
      (VOfA[us]) =
    KOfA[us, ds] * ((((mergeCoordOn S.outer Y.O (List.length us) ds) ⊗ₖ (1 : Matrix WOf[us] WOf[us] ℂ))ᴴ ⊗ₖ ONEA) *
      (VOfA[us]))

set_option hygiene false in
local notation "CSPM" => strandConsSplitM Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t))
  (pairsEquiv Y N Sw ts (fun i => cs i.succ))

set_option hygiene false in
local notation "CSPL" => strandConsSplitL Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t))
  (pairsEquiv Y N Sw ts (fun i => cs i.succ))

set_option hygiene false in
local notation "CSPR" => strandConsSplitR Y Z UT VR eZ (copyBaseEquiv Y (cs 0) (Sw t))
  (pairsEquiv Y N Sw ts (fun i => cs i.succ))

set_option hygiene false in
local notation "GKA" => ((((rtensorMat (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y)
    (copyAppendEquiv Y) (p UT)) FYw[VR]).submatrix
      ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
      ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)).submatrix CSPM CSPL)ᴴ)

set_option hygiene false in
local notation "RHODA" => (Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cs 0) (Sw t)).symm.prodCongr
  eZ.symm)

set_option hygiene false in
local notation "TDWA" => (ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) UT)) Y.O.sort Y.O.res.ι)
  ((FCTY) e')).submatrix (RHODA) (RHODA)

/-- **The cell-level cut at every list of codes and every list of pairs from the step at the first code**
(Lemma 15.17): by induction on the list (`copyCutStar_all`), the star form at the empty list (`copyCutStar_nil`) and
the step from `ts` to `t :: ts` (`copyCutStar_cons_of_step`), where the step at the first code may use the star form
at the later codes. -/
theorem strandCutCell_all_of_steps {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (he : e ≫ e = e)
    (hdag : ((CTY) e)ᴴ = (CTY) e) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (κ : ∀ U, U ⊗ Z ⟶ Z ⊗ U) (e' : Z ⟶ Z)
    (copyCut_reads : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) e)
    (copyAdj_transport : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (copyPass_unit : p (𝟙_ (Detectors.Alpha.AWords (FObjY))) = (ρ_ Z).hom ≫ e' ≫ (λ_ Z).inv)
    (htens : CopyPassesTensor Y (Z := Z) p)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (hstep : ∀ (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O),
      STARA[ts, (fun i => cs i.succ)] →
        AMRGA * (OGNA * (LATERA * VSHA)) = (GKA).submatrix SIGA id * (AMRGA * (LATERA * VSHA)))
    (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O) :
    (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ (1 : Matrix WOf[ts] WOf[ts] ℂ))ᴴ) *
        strandListPresentedPass Y N Sw eI A Q ts * (VOfA[ts]) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          (WOf[ts]) * KOfA[ts, cs] *
        (strandListOldConj Y N Sw e ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEA)) :=
  strandCutCell_all_of_star Y N Sw eI emb e Z eZ κ Q
    (strandCopyCutStar_all Y N Sw eI emb e Z eZ κ Q (strandCopyCutStar_nil Y N Sw eI emb e he hdag Z eZ p κ e' copyCut_reads
      copyAdj_transport copyPass_unit Q)
      (fun t ts cs ih => strandCopyCutStar_cons_of_step Y N Sw eI emb e Z eZ p κ copyAdj_transport htens Q t ts cs (hstep t ts cs ih) ih))
    ts cs

/-- **The cell-level cut at every list of codes and every list of pairs from the step at the first code**
(Lemma 15.17): by induction on the list (`copyCutStar_all`), the star form at the empty list (`copyCutStar_nil`) and
the step from `ts` to `t :: ts` (`copyCutStar_cons_of_step`), where the step at the first code may use the star form
at the later codes. -/
theorem cutCell_all_of_steps (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (hstep : ∀ (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O),
      STAR[ts, (fun i => cs i.succ)] →
        AMRG * (OGN * (LATER * VSH)) = (GK).submatrix SIG id * (AMRG * (LATER * VSH)))
    (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O) :
    (ONEX ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ (1 : Matrix WOf[ts] WOf[ts] ℂ))ᴴ) *
        listPresentedPass Y N Sw eI x Q ts * (VOf[ts]) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
          (WOf[ts]) * KOf[ts, cs] *
        (listOldConj Y N Sw x ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEX)) :=
  cutCell_all_of_star Y N Sw eI emb x Q
    (copyCutStar_all Y N Sw eI emb x Q (copyCutStar_nil Y N Sw eI emb x Q)
      (fun t ts cs ih => copyCutStar_cons_of_step Y N Sw eI emb x Q t ts cs (hstep t ts cs ih) ih)) ts cs

end Hcode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
