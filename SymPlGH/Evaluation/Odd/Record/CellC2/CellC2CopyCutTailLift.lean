module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutSteps
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutTailCell
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinRule
public import SymPlGH.Evaluation.Odd.Fine.LtensorAbsorb
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The merged later vector lies in the range of the lift beside the word of the first code (Lemma 15.17)

Lemma 15.17 (the copies over the position pairs, each with its passage), Lemma 13.19.

* `RNatCell.strandPairs_mul_liftId`: the transported passage of the strand of the lift through the later words, read
  on pairs, absorbs the transported identity of the lift on its source (`copyTransport_mul_rtensor_id`);
* `RNatCell.copyCut_tail_lift_fix`: **the support of the merged later vector** (`D J Z = J Z`): given the star form at
  the later codes, the merged vector of the later codes before the first code acts is fixed by the transported
  identity of the lift moved past the word of the first code (`copyCut_tailRange`, `copyCut_tail`,
  `copyCutTail_merge`, `Fine.ltensorMat_absorb_adj`).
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

section GenericAbsorb

open CategoryTheory MonoidalCategory

variable {Ca : Type*} [Category Ca] [MonoidalCategory Ca] [Preadditive Ca] [Linear ℂ Ca]
  [MonoidalPreadditive Ca] [MonoidalLinear ℂ Ca] {La : Type} {fa : La → Ca} {k : ℕ} {Wd : Type}
  (Yt : Wd → Type) [∀ w, Fintype (Yt w)] [∀ w, DecidableEq (Yt w)]
  (bw : Detectors.Alpha.AWords fa → Wd)
  (T : ∀ {U W : Detectors.Alpha.AWords fa}, (U ⟶ W) →
    Matrix (Fin k × Yt (bw W)) (Fin k × Yt (bw U)) ℂ)
  (ae : ∀ A B : Detectors.Alpha.AWords fa, Yt (bw (A ⊗ B)) ≃ Yt (bw A) × Yt (bw B))
  (c : ∀ W : Detectors.Alpha.AWords fa, Matrix (Yt (bw W) × Fin k) (Fin k × Yt (bw W)) ℂ)
  (hcomp : ∀ {U U' W : Detectors.Alpha.AWords fa} (g : U ⟶ U') (h : U' ⟶ W),
    T (g ≫ h) = T h * T g)
  (hten : ∀ {A B A' B' : Detectors.Alpha.AWords fa} (g : A ⟶ A') (h : B ⟶ B'),
    (T (g ⊗ₘ h)).submatrix ((Equiv.refl (Fin k)).prodCongr (ae A' B').symm)
      ((Equiv.refl (Fin k)).prodCongr (ae A B).symm) = ltensorMat (c A') (T h) * rtensorMat (T g) (Yt (bw B)))

include hcomp hten in
/-- **A transported map out of `Z ⊗ U`, read on pairs, absorbs the transport of the identity of `Z` on its
source.** -/
theorem pairsRead_mul_rtensor_id (Z U : Detectors.Alpha.AWords fa) (g : Z ⊗ U ⟶ U ⊗ Z) :
    pairsRead Yt bw T ae g * rtensorMat (T (𝟙 Z)) (Yt (bw U)) = pairsRead Yt bw T ae g := by
  have tcomp : pairsRead Yt bw T ae ((𝟙 Z ⊗ₘ 𝟙 U) ≫ g) =
      pairsRead Yt bw T ae g * pairsRead Yt bw T ae (𝟙 Z ⊗ₘ 𝟙 U) := by
    unfold pairsRead
    beta_reduce
    rw [hcomp]
    exact (Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (Fin k)).prodCongr (ae Z U).symm) _).symm
  have hentry : pairsRead Yt bw T ae g * (ltensorMat (c Z) (T (𝟙 U)) * rtensorMat (T (𝟙 Z)) (Yt (bw U))) =
      pairsRead Yt bw T ae g := by
    have e := hten (𝟙 Z) (𝟙 U)
    rw [← e]
    change pairsRead Yt bw T ae g * pairsRead Yt bw T ae (𝟙 Z ⊗ₘ 𝟙 U) = _
    rw [← tcomp, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  have idm : T (𝟙 Z) * T (𝟙 Z) = T (𝟙 Z) := by rw [← hcomp, Category.comp_id]
  calc pairsRead Yt bw T ae g * rtensorMat (T (𝟙 Z)) (Yt (bw U))
      = pairsRead Yt bw T ae g * (ltensorMat (c Z) (T (𝟙 U)) * rtensorMat (T (𝟙 Z)) (Yt (bw U))) *
          rtensorMat (T (𝟙 Z)) (Yt (bw U)) := by rw [hentry]
    _ = pairsRead Yt bw T ae g * (ltensorMat (c Z) (T (𝟙 U)) *
          rtensorMat (T (𝟙 Z) * T (𝟙 Z)) (Yt (bw U))) := by
        rw [rtensorMat_mul]
        simp only [Matrix.mul_assoc]
    _ = pairsRead Yt bw T ae g := by rw [idm, hentry]

include hcomp hten in
/-- **A transported map out of `Z ⊗ U`, read on pairs, absorbs the transport of an idempotent `f` of `Z` on its
source**, when it absorbs `f ⊗ 1` and the transport of `f ⊗ 1` is also `f` moved beside the transported identity of
`U` in the interchanged order. -/
theorem pairsRead_mul_rtensor_cut (Z U : Detectors.Alpha.AWords fa) (g : Z ⊗ U ⟶ U ⊗ Z) (f : Z ⟶ Z)
    (hf : f ≫ f = f) (hg : (f ⊗ₘ 𝟙 U) ≫ g = g)
    (hten' : (T (f ⊗ₘ 𝟙 U)).submatrix ((Equiv.refl (Fin k)).prodCongr (ae Z U).symm)
      ((Equiv.refl (Fin k)).prodCongr (ae Z U).symm) = rtensorMat (T f) (Yt (bw U)) * ltensorMat (c Z) (T (𝟙 U))) :
    pairsRead Yt bw T ae g * rtensorMat (T f) (Yt (bw U)) = pairsRead Yt bw T ae g := by
  have tcomp : pairsRead Yt bw T ae ((f ⊗ₘ 𝟙 U) ≫ g) =
      pairsRead Yt bw T ae g * pairsRead Yt bw T ae (f ⊗ₘ 𝟙 U) := by
    unfold pairsRead
    beta_reduce
    rw [hcomp]
    exact (Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (Fin k)).prodCongr (ae Z U).symm) _).symm
  rw [hg] at tcomp
  have h1 : pairsRead Yt bw T ae (f ⊗ₘ 𝟙 U) = ltensorMat (c Z) (T (𝟙 U)) * rtensorMat (T f) (Yt (bw U)) := hten f (𝟙 U)
  have h2 : pairsRead Yt bw T ae (f ⊗ₘ 𝟙 U) = rtensorMat (T f) (Yt (bw U)) * ltensorMat (c Z) (T (𝟙 U)) := hten'
  have hRR : rtensorMat (T f) (Yt (bw U)) * rtensorMat (T f) (Yt (bw U)) = rtensorMat (T f) (Yt (bw U)) := by
    rw [← rtensorMat_mul, ← hcomp, hf]
  calc pairsRead Yt bw T ae g * rtensorMat (T f) (Yt (bw U))
      = pairsRead Yt bw T ae g * (rtensorMat (T f) (Yt (bw U)) *
          (ltensorMat (c Z) (T (𝟙 U)) * rtensorMat (T f) (Yt (bw U)))) := by
        conv_lhs => rw [tcomp, h2]
        simp only [Matrix.mul_assoc]
    _ = pairsRead Yt bw T ae g * (rtensorMat (T f) (Yt (bw U)) * ltensorMat (c Z) (T (𝟙 U))) := by
        rw [← h1, h2, ← Matrix.mul_assoc (rtensorMat (T f) (Yt (bw U))), hRR]
    _ = pairsRead Yt bw T ae g := by rw [← h2, ← tcomp]

end GenericAbsorb

section HermReindex

/-- A matrix whose reading through a bijection is Hermitian is Hermitian. -/
theorem conjTranspose_eq_of_submatrix {m n : Type} (M : Matrix m m ℂ) (σ : n ≃ m)
    (h : (M.submatrix σ σ)ᴴ = M.submatrix σ σ) : Mᴴ = M := by
  have h2 := congrArg (fun N => N.submatrix σ.symm σ.symm) h
  simp only [Matrix.conjTranspose_submatrix, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
    Matrix.submatrix_id_id] at h2
  exact h2

end HermReindex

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

open scoped Notation.CNS_AMRG_etc Notation.SIG Notation.RHOD_TDW

open scoped Notation.AWY Notation.CTadjY Notation.CTY Notation.LObjY Notation.EDagY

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

/-- **The transported passage of a strand through a word, read on pairs, absorbs the transported cut of the strand
on its source**, from the idempotence of the cut and its absorption by the passages. -/
theorem strandPairs_mul_cut {Z : Detectors.Alpha.AWords (FObjY)} (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z) (e' : Z ⟶ Z)
    (copyCut_idem : e' ≫ e' = e') (copyCut_absorbs : ∀ U, (e' ▷ U) ≫ p U = p U) (V : Detectors.Alpha.AWords (FObjY)) :
    pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y) (p V) *
        rtensorMat ((FCTY) e') (FYw[V]) =
      pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y) (p V) :=
  pairsRead_mul_rtensor_cut (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
    (fun W => S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) W)) Y.O.sort Y.O.res.ι) (copyTransport_comp Y)
    (copyTransport_tensorHom_mats Y) Z V (p V) e' copyCut_idem
    (by rw [MonoidalCategory.tensorHom_id]; exact copyCut_absorbs V) (copyTransport_tensorHom_mats' Y e' (𝟙 V))

set_option maxHeartbeats 1200000 in
/-- **The support of the merged later vector** (Lemma 15.17): given the star form at the later codes, the merged
vector of the later codes before the first code acts is fixed by the transported identity of the lift moved past the
word of the first code. -/
theorem strandCopyCut_tail_lift_fix {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (hd : (AWY).adjoint e = e)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U, Z ⊗ U ⟶ U ⊗ Z) (κ : ∀ U, U ⊗ Z ⟶ Z ⊗ U) (e' : Z ⟶ Z) (copyCut_idem : e' ≫ e' = e')
    (copyCut_reads : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) e)
    (copyCut_absorbs : ∀ U, (e' ▷ U) ≫ p U = p U)
    (copyAdj_transport : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (IH : STARA[ts, (fun i => cs i.succ)]) :
    TDWA * stepRowsR (AMRGA * (LATERA * VSHA)) = stepRowsR (AMRGA * (LATERA * VSHA)) := by
  obtain ⟨Ψ, hΨ⟩ := strandCopyCut_tailRange Y N Sw eI emb e t ts cs
  have hT := strandCopyCut_tail Y N Sw eI emb e Z eZ p κ copyAdj_transport Q t ts cs Ψ IH hΨ
  have hY := strandCopyCutTail_merge Y N Sw eI emb e Q t ts cs
  have hCe : ((CTY) e)ᴴ = (CTY) e := by rw [← (CTadjY) e, hd]
  have hH : ((FCTY) e')ᴴ = (FCTY) e' :=
    conjTranspose_eq_of_submatrix _ ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) (by rw [copyCut_reads]; exact hCe)
  have hc := (compPass_old_unitary S.outer Y.O (Fine.wordCar (PcY) ((FBaseY) UT))).2
  have hg := strandPairs_mul_cut Y p e' copyCut_idem copyCut_absorbs VR
  have hE : (rtensorMat ((FCTY) e') (FYw[VR]))ᴴ = rtensorMat ((FCTY) e') (FYw[VR]) :=
    (Fine.rtensorMat_conjTranspose _ _).trans (congrArg (fun M => rtensorMat M (FYw[VR])) hH)
  have hA := Fine.ltensorMat_absorb_adj _ hc _ _ hE hg
  have hR3 := Fine.ltensorMat_absorb_adj_reix _ _ _ ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _))
    (CSPR) (CSPM) hA
  have hTY := hT.trans hY
  have hfix := (congrArg (HMul.hMul _) hTY.symm).trans (((Matrix.mul_assoc _ _ _).symm.trans
    (congrArg (fun M => M * _) hR3)).trans hTY)
  have hDb := fun a w xx wr a' w' xx' wr' => Fine.ltensorMat_rtensorMat_reix_apply
    (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) UT)) Y.O.sort Y.O.res.ι) ((FCTY) e') (W := FYw[VR])
    (copyBaseEquiv Y (cs 0) (Sw t)).symm eZ.symm (pairsEquiv Y N Sw ts (fun i => cs i.succ)).symm
    a w xx wr a' w' xx' wr'
  have hS := stepRowsR_beside (TDWA) _ hDb (AMRGA * (LATERA * VSHA))
  exact hS.symm.trans (congrArg stepRowsR hfix)

/-- **The transported passage of the strand through a word, read on pairs, absorbs the transported identity of the
lift on its source.** -/
theorem strandPairs_mul_liftId (x : Bool) (V : Detectors.Alpha.AWords (FObjY)) :
    pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y) (copyStrandPassF Y x V) *
        rtensorMat ((FCTY) (𝟙 (FXl[x]))) (FYw[V]) =
      pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y) (copyStrandPassF Y x V) := by
  exact pairsRead_mul_rtensor_id (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y) (copyAppendEquiv Y)
    (fun W => S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) W)) Y.O.sort Y.O.res.ι) (copyTransport_comp Y)
    (copyTransport_tensorHom_mats Y) (FXl[x]) V (copyStrandPassF Y x V)

set_option maxHeartbeats 1200000 in
/-- **The support of the merged later vector** (Lemma 15.17): given the star form at the later codes, the merged
vector of the later codes before the first code acts is fixed by the transported identity of the lift moved past the
word of the first code. -/
theorem copyCut_tail_lift_fix (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (IH : STAR[ts, (fun i => cs i.succ)]) :
    TDW * stepRowsR (AMRG * (LATER * VSH)) = stepRowsR (AMRG * (LATER * VSH)) := by
  kernel_exact strandCopyCut_tail_lift_fix Y N Sw eI emb (𝟙 (cellLiftLetter Y x))
    ((AWY).adjoint_id _) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (copyStrandPassF Y x) (copyStrandPassFAdj Y x) (𝟙 (copyLiftLetter Y x)) (Category.id_comp _)
    (by kernel_exact copyTransport_id_liftLetter Y x)
    (fun U => by rw [MonoidalCategory.id_whiskerRight, Category.id_comp])
    (fun U => by kernel_exact copyTransport_strandAdj Y x U) Q t ts cs IH

end Hcode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
