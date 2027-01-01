module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutStepStar
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutStepCross
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellC2.Notation

/-!
# The step at the first code from the merged code passage and the comparison at independent positions
(Section 15)

Lemmas 13.19, 15.16 and 15.17.

* `RNatCell.copyCut_step_of_cross`: **the step at the first code** (`hstep` of `copyCutStar_cons_of_step`) at any first
  pair `cs 0`, from the merged relative passage `M = G J` and the merged code `A J = J` of the first code at `cs 0`, the
  comparison `G A D = K A D` of the host cable with the transported strand at independent positions, and the support
  `D J Z = J Z` of the merged vector of the later codes (`step_of_cross_algebra`, `stepL_apply`, `stepR_apply`).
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

open scoped Notation.CNS_AMRG_etc Notation.SIG Notation.VCS Notation.CPT Notation.E0T

open scoped Notation.EActZ Notation.LObjY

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

set_option maxHeartbeats 600000 in
/-- **The step at the first code from the merged code passage, the comparison at independent positions and the
support of the merged later vector** (Section 15): at any first pair `cs 0`. -/
theorem strandCopyCut_step_of_cross (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hΛ : ∀ t, CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (ha : e.hom ∈ (EActZ).actual) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (Gt : Matrix (Fine.wordTy (YB) ((CBaseY) A) × (N.G.code t).H)
      ((N.G.code t).H × Fine.wordTy (YB) ((CBaseY) A)) ℂ)
    (hT : MatrixPassNatural Gt (Q t) (emb t))
    (hG : ∀ s, ProbeHalfBraid ((N.newCodeCarrier t).pass s)
      ((Fine.wordCar (PcY) ((CBaseY) A)).pass s) Gt)
    (Lt G : Matrix (Fin Y.O.k × (XA × WT)) (Fin Y.O.k × (WT × XA)) ℂ)
    (Am D : Matrix (Fin Y.O.k × (WT × XA)) (Fin Y.O.k × (WT × XA)) ℂ)
    (hGk : ∀ (a : Fin Y.O.k) (w : WT) (xx : XA) (wr : WR) (a' : Fin Y.O.k) (w' : WT) (xx' : XA) (wr' : WR),
      (GKA).submatrix SIGA id (a, (w, (xx, wr))) (a', (w', (xx', wr'))) =
        Lt (a, (xx, w)) (a', (w', xx')) * if wr = wr' then 1 else 0)
    (hM : ((stepOne S.outer Y.O (cs 0))ᴴ ⊗ₖ (1 : Matrix (XA × WT) (XA × WT) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (strandCodeRelPass Y N Sw eI (A := A) Q t * E0TA)).submatrix
          (fun r : (Fin Y.O.k × PP) × (XA × WT) => (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
      G * (((stepOne S.outer Y.O (cs 0))ᴴ ⊗ₖ (1 : Matrix (WT × XA) (WT × XA) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0TA)).submatrix
          (fun c : (Fin Y.O.k × PP) × (WT × XA) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id))
    (hA : Am * (((stepOne S.outer Y.O (cs 0))ᴴ ⊗ₖ (1 : Matrix (WT × XA) (WT × XA) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0TA)).submatrix
          (fun c : (Fin Y.O.k × PP) × (WT × XA) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
      ((stepOne S.outer Y.O (cs 0))ᴴ ⊗ₖ (1 : Matrix (WT × XA) (WT × XA) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0TA)).submatrix
          (fun c : (Fin Y.O.k × PP) × (WT × XA) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id)
    (hX : G * Am * D = Lt * Am * D)
    (hD : D * stepRowsR (AMRGA * (LATERA * VSHA)) = stepRowsR (AMRGA * (LATERA * VSHA))) :
    AMRGA * (OGNA * (LATERA * VSHA)) = (GKA).submatrix SIGA id * (AMRGA * (LATERA * VSHA)) := by
  have hR := strandListPresentProj_range Y N Sw eI emb hemb hΛ e ha (t :: ts)
  have hV := (congrArg (fun M => M.submatrix
    (fun r : (Fin Y.O.k × ZT) × (WT × (WR × XA)) => ((r.1, (r.2.1, r.2.2.1)), r.2.2.2)) id) hR).trans
    (mul_submatrix_rows _ _ _)
  have hRP : AMRGA * (LATERA * VCSA) * strandListOldProjR Y N Sw eI emb e (t :: ts) = AMRGA * (LATERA * VSHA) := by
    rw [hV]
    exact (Matrix.mul_assoc _ _ _).trans (congrArg (HMul.hMul _) (Matrix.mul_assoc _ _ _))
  have hD' := hD
  rw [← hRP] at hD'
  have key := step_of_cross_algebra (stepOne S.outer Y.O (cs 0)) (strandCodeRelPass Y N Sw eI (A := A) Q t) (E0TA) Lt G Am D
    (strandStepVec Y N Sw eI emb (A := A) Q t ts cs) (AMRGA * (OGNA * (LATERA * VCSA))) (AMRGA * (LATERA * VCSA)) ((GKA).submatrix SIGA id)
    (strandListOldProjR Y N Sw eI emb e (t :: ts))
    (fun a w xx wr c => strandStepL_apply Y N Sw eI emb (A := A) Q t ts cs Gt hT hG (hΛ t) a w xx wr c.1.1 c.1.2.1 c.1.2.2 c.2)
    (fun a w xx wr c => strandStepR_apply Y N Sw eI emb (A := A) Q t ts cs (hΛ t) a w xx wr c.1.1 c.1.2.1 c.1.2.2 c.2)
    hGk hM hA hX hD'
  exact step_mul_right_of _ _ _ _ _ _ _ hV key

set_option maxHeartbeats 600000 in
/-- **The step at the first code from the merged code passage, the comparison at independent positions and the
support of the merged later vector** (Section 15): at any first pair `cs 0`. -/
theorem copyCut_step_of_cross (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hΛ : ∀ t, CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (Gt : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) × (N.G.code t).H)
      ((N.G.code t).H × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ)
    (hT : MatrixPassNatural Gt (Q t) (emb t))
    (hG : ∀ s, ProbeHalfBraid ((N.newCodeCarrier t).pass s)
      ((Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))).pass s) Gt)
    (Lt G : Matrix (Fin Y.O.k × (XC × WT)) (Fin Y.O.k × (WT × XC)) ℂ)
    (A D : Matrix (Fin Y.O.k × (WT × XC)) (Fin Y.O.k × (WT × XC)) ℂ)
    (hGk : ∀ (a : Fin Y.O.k) (w : WT) (xx : XC) (wr : WR) (a' : Fin Y.O.k) (w' : WT) (xx' : XC) (wr' : WR),
      (GK).submatrix SIG id (a, (w, (xx, wr))) (a', (w', (xx', wr'))) =
        Lt (a, (xx, w)) (a', (w', xx')) * if wr = wr' then 1 else 0)
    (hM : ((stepOne S.outer Y.O (cs 0))ᴴ ⊗ₖ (1 : Matrix (XC × WT) (XC × WT) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (codeRelPass Y N Sw eI x Q t * E0T)).submatrix
          (fun r : (Fin Y.O.k × PP) × (XC × WT) => (r.1.1, ((r.1.2, r.2.1), r.2.2))) id =
      G * (((stepOne S.outer Y.O (cs 0))ᴴ ⊗ₖ (1 : Matrix (WT × XC) (WT × XC) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0T)).submatrix
          (fun c : (Fin Y.O.k × PP) × (WT × XC) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id))
    (hA : A * (((stepOne S.outer Y.O (cs 0))ᴴ ⊗ₖ (1 : Matrix (WT × XC) (WT × XC) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0T)).submatrix
          (fun c : (Fin Y.O.k × PP) × (WT × XC) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id) =
      ((stepOne S.outer Y.O (cs 0))ᴴ ⊗ₖ (1 : Matrix (WT × XC) (WT × XC) ℂ)) *
        ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (E0T)).submatrix
          (fun c : (Fin Y.O.k × PP) × (WT × XC) => (c.1.1, ((c.1.2, c.2.1), c.2.2))) id)
    (hX : G * A * D = Lt * A * D)
    (hD : D * stepRowsR (AMRG * (LATER * VSH)) = stepRowsR (AMRG * (LATER * VSH))) :
    AMRG * (OGN * (LATER * VSH)) = (GK).submatrix SIG id * (AMRG * (LATER * VSH)) := by
  kernel_exact strandCopyCut_step_of_cross Y N Sw eI emb hemb hΛ (𝟙 (cellLiftLetter Y x)) ((EActZ).id_mem _) (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x) Q t ts cs Gt hT hG Lt G A D hGk hM hA hX hD

end Hcode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
