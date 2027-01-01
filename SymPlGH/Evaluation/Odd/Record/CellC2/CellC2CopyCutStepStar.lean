module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCodeRegroup
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutConsNt
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutStepStar
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutStepSides
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellC2.Notation

/-!
# The step at the first code on the realized range (Lemmas 15.17 and 13.19)

Lemma 15.17 (the merges made one pair at a time, the later pairs crossing the first code;
the singleton star at the first pair), Lemma 13.19.

* `RNatCell.stepVec`: the vector on the coordinates of the first code `t`: the code crossing the old frame, after the
  merge of the later pairs after the passage relative to the later pairs on the coordinates of the later codes;
* `RNatCell.stepL_apply`: **the merge after the code part after the later passage, on the coordinates of the codes,
  is the step merge of the first pair after the relative passage of `t` after `stepVec`** (`lhsSplit_algebra`,
  `side_rel_apply`, `consSide_algebra`, `codePartCell_natural`, `consSide_vector`);
* `RNatCell.stepR_apply`: **the merge after the later passage, on the coordinates of the codes, is the step merge of the
  first pair after the coordinates of `t` after `stepVec`** (`laterCodes_apply`, `regroup_natural_apply`);
* `RNatCell.copyCut_step_of_star`: **the step at the first code (`hstep` of `copyCutStar_cons_of_step`) from the
  singleton star at the first pair on the range of `t` with the realized projection inserted**, the merge-reads, and the
  merged vector after the realized projection in the range of the transported identity (`step_of_star_algebra`).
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

open scoped Notation.LObjY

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

/-- **The vector on the coordinates of the first code**: the code crossing the old frame, after the merge of the later
pairs after the passage relative to the later pairs on the coordinates of the later codes. -/
def strandStepVec (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O) :
    Matrix (Fin Y.O.k × ((N.G.code t).H × XA)) (WR × ((Fin Y.O.k × ((N.G.code t).H × N.G.word ts)) × XA)) ℂ :=
  Matrix.of fun r c => ∑ a₂ : Fin Y.O.k, ∑ b' : Fin Y.O.k, ∑ h'' : (N.G.code t).H,
    star (CPT (h'', a₂) (r.1, r.2.1)) * CPT (h'', b') (c.2.1.1, c.2.1.2.1) *
      ∑ g : ZR, star (MR (b', g) a₂) * strandListRelCodes Y N Sw eI emb (A := A) Q ts ((g, r.2.2), c.1) (c.2.1.2.2, c.2.2)

/-- **The merge after the code part after the later passage, on the coordinates of the codes**, entrywise: the step
merge of the first pair after the relative passage of `t` after `stepVec` (Lemma 15.17). -/
theorem strandStepL_apply (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (Gt : Matrix (Fine.wordTy (YB) ((CBaseY) A) × (N.G.code t).H)
      ((N.G.code t).H × Fine.wordTy (YB) ((CBaseY) A)) ℂ)
    (hT : MatrixPassNatural Gt (Q t) (emb t))
    (hG : ∀ s, ProbeHalfBraid ((N.newCodeCarrier t).pass s)
      ((Fine.wordCar (PcY) ((CBaseY) A)).pass s) Gt)
    (hΛ : CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    (a : Fin Y.O.k) (w : WT) (xx : XA) (wr : WR) (b : Fin Y.O.k) (h : (N.G.code t).H) (ω : N.G.word ts) (x' : XA) :
    (AMRGA * (OGNA * (LATERA * VCSA))) (a, (w, (xx, wr))) ((b, (h, ω)), x') =
      ∑ a₁ : Fin Y.O.k, ∑ U : PP, star (stepOne S.outer Y.O (cs 0) (a₁, U) a) *
        ∑ h' : (N.G.code t).H, ∑ x₁ : XA, (strandCodeRelPass Y N Sw eI (A := A) Q t * (E0TA)) ((U, xx), w) (h', x₁) *
          strandStepVec Y N Sw eI emb (A := A) Q t ts cs (a₁, (h', x₁)) (wr, ((b, (h, ω)), x')) := by
  have hRel := strandListRelPass_cons_split Y N Sw eI (A := A) Q t ts
  have hL := lhsSplit_algebra (T := Fin Y.O.k) (CNS) (mergeCoordOn S.outer Y.O (ts.length + 1) cs)
    (strandCodePartPass Y N Sw eI (A := A) Q t ts) (ltensorMat (SPW) (LRPA)) (strandListRelPass Y N Sw eI (A := A) Q (t :: ts))
    (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEA) hRel
  have e1 := congrFun (congrFun hL (a, (w, (xx, wr)))) ((b, (h, ω)), x')
  refine e1.symm.trans ?_
  have e2 := side_rel_apply (mergeCoordOn S.outer Y.O (ts.length + 1) cs) (strandListRelPass Y N Sw eI (A := A) Q (t :: ts))
    (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI (t :: ts) * FrameChain.listEmb emb (t :: ts)) a b xx x'
    (w, wr) (h, ω)
  refine (congrFun (congrFun (Matrix.mul_assoc _ _ _) (a, (xx, (w, wr)))) ((b, (h, ω)), x')).trans (e2.trans ?_)
  have hC : ∀ (f : ZT) (r : XA × (WT × WR)) (h : (N.G.code t).H) (ω : N.G.word ts) (x' : XA),
      strandListRelCodes Y N Sw eI emb (A := A) Q (t :: ts) ((f, r.1), r.2) ((h, ω), x') =
        ∑ g : ZR, ∑ y : XA × WR, strandCodePartCell Y N Sw eI emb (A := A) Q t ts ((f, r.1), r.2) (h, (g, y.1), y.2) *
          strandListRelCodes Y N Sw eI emb (A := A) Q ts ((g, y.1), y.2) (ω, x') := by
    intro f r h ω x'
    rw [strandListRelCodes_cons_apply]
    simp only [Fintype.sum_prod_type]
    rfl
  have hMC := mergeCoordOn_reorder S.outer Y.O ts.length cs
  have hMN := mergeCoordOn_cross_apply S.outer Y.O (N.newCodeCarrier t) ts.length (Fin.tail cs)
  have H := consSide_algebra (K := Fin Y.O.k) (Pt := PP) (Pn := ZR) (Pn1 := ZT) (R := XA × (WT × WR))
    (Y := XA × WR) (Ht := (N.G.code t).H) (Wd := N.G.word ts) (Xc := XA)
    (Fin.consEquiv fun _ : Fin (ts.length + 1) => PP).symm
    (fun q b => mergeCoordOn S.outer Y.O (ts.length + 1) cs q b)
    (fun q b => mergeCoordOn S.outer Y.O ts.length (Fin.tail cs) q b) (fun q b => stepOne S.outer Y.O (cs 0) q b)
    (fun q q' => slotPairsPass (FrameChain.pairCarrier S.outer) ts.length q q') hMC
    (fun q c => strandListRelCodes Y N Sw eI emb (A := A) Q (t :: ts) ((q.1, q.2.1), q.2.2) ((c.1, c.2.1), c.2.2))
    (fun q c => strandListRelCodes Y N Sw eI emb (A := A) Q ts ((q.1, q.2.1), q.2.2) c)
    (fun q c => strandCodePartCell Y N Sw eI emb (A := A) Q t ts ((q.1, q.2.1), q.2.2) (c.1, (c.2.1, c.2.2.1), c.2.2.2))
    (fun q c => if q.2.2.2 = c.2.2 then strandCodeRelCoords Y N Sw eI emb (A := A) Q t ((q.1, q.2.1), q.2.2.1) (c.1, c.2.1)
      else 0)
    (fun q c => star (slotPairsPass (N.newCodeCarrier t) ts.length (c.1, c.2) (q.1, q.2)))
    (fun q c => star (CPT (c.1, c.2) (q.1, q.2)))
    (fun q c => CPT (q.1, q.2) (c.1, c.2))
    (fun f r h ω x' => hC f r h ω x')
    (fun G U r h g y => strandCodePartCell_natural Y N Sw eI emb (A := A) Q t ts Gt hT hG hΛ G U r h g y) hMN a b (xx, (w, wr))
    x' h ω
  refine H.trans ?_
  have V := consSide_vector (fun q b => stepOne S.outer Y.O (cs 0) q b)
    (fun U h' x₁ => strandCodeRelCoords Y N Sw eI emb (A := A) Q t ((U, xx), w) (h', x₁))
    (fun q c => star (CPT (c.1, c.2) (q.1, q.2))) (fun q c => CPT (q.1, q.2) (c.1, c.2))
    (fun q b => mergeCoordOn S.outer Y.O ts.length (Fin.tail cs) q b)
    (fun q c => strandListRelCodes Y N Sw eI emb (A := A) Q ts ((q.1, q.2.1), q.2.2) c) a b h wr ω x'
  exact V

/-- **The merge after the later passage, on the coordinates of the codes**, entrywise: the step merge of the first
pair after the coordinates of `t` after `stepVec` (Lemma 15.17). -/
theorem strandStepR_apply (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (hΛ : CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    (a : Fin Y.O.k) (w : WT) (xx : XA) (wr : WR) (b : Fin Y.O.k) (h : (N.G.code t).H) (ω : N.G.word ts) (x' : XA) :
    (AMRGA * (LATERA * VCSA)) (a, (w, (xx, wr))) ((b, (h, ω)), x') =
      ∑ a₁ : Fin Y.O.k, ∑ U : PP, star (stepOne S.outer Y.O (cs 0) (a₁, U) a) *
        ∑ h' : (N.G.code t).H, ∑ x₁ : XA, (E0TA) ((U, w), xx) (h', x₁) *
          strandStepVec Y N Sw eI emb (A := A) Q t ts cs (a₁, (h', x₁)) (wr, ((b, (h, ω)), x')) := by
  have hV' : listCodesIncl Y N Sw eI emb (t :: ts) =
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ (regroupStepGen (Wr := WR) (CNS) (SPW) *
        ((ofEquiv (eI t) * emb t) ⊗ₖ (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts *
          FrameChain.listEmb emb ts)))).submatrix (Equiv.prodAssoc _ _ _) id := by
    rw [listCodesIncl_cons_group, ← mul_kronecker_mul]
    rfl
  rw [hV']
  have e := laterCodes_apply (CNS) (mergeCoordOn S.outer Y.O (ts.length + 1) cs) (SPW)
    (slotPairsPass_unitary (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length).2 (strandListRelPass Y N Sw eI (A := A) Q ts)
    (ofEquiv (eI t) * emb t) (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts * FrameChain.listEmb emb ts)
    a w xx wr b h ω x'
  refine e.trans ?_
  have hbox : ∀ g G : ZR, (passageBlock (successiveCarrierPassage
      (slotPairsPass (FrameChain.pairCarrier S.outer) ts.length) (SPW)) g G)ᴴ * (ofEquiv (eI t) * emb t) =
      (ofEquiv (eI t) * emb t) * (passageBlock (slotPairsPass (N.newCodeCarrier t) ts.length) g G)ᴴ := by
    intro g G
    have h1 := slotPairsPass_hom hΛ.adjoint ts.length g G
    rw [slotPairsPass_tensor (FrameChain.pairCarrier S.outer) (Fine.wordCar (PcY) ((CBaseY) (Sw t)))] at h1
    have h2 := congrArg conjTranspose h1
    simp only [conjTranspose_mul, conjTranspose_conjTranspose] at h2
    exact h2.symm
  have hE0 : ∀ (U : PP) (r : XA × (WT × WR)) (h' : (N.G.code t).H) (y : XA × WR),
      (if r.2.2 = y.2 then (if r.1 = y.1 then (ofEquiv (eI t) * emb t) (U, r.2.1) h' else 0) else 0) =
        (if r.2.2 = y.2 then (E0TA) ((U, r.2.1), r.1) (h', y.1) else 0) := by
    intro U r h' y
    by_cases h1 : r.2.2 = y.2
    · simp only [h1, ite_true]
      have e : (E0TA) ((U, r.2.1), r.1) (h', y.1) = (ofEquiv (eI t) * emb t) (U, r.2.1) h' * ONEA r.1 y.1 := rfl
      rw [e]
      by_cases h2 : r.1 = y.1
      · simp only [h2, ite_true]
        rw [h2, Matrix.one_apply_eq, mul_one]
      · simp only [h2, ite_false, Matrix.one_apply_ne h2, mul_zero]
    · simp only [h1, ite_false]
  have hMC := mergeCoordOn_reorder S.outer Y.O ts.length cs
  have hMN := mergeCoordOn_cross_apply S.outer Y.O (N.newCodeCarrier t) ts.length (Fin.tail cs)
  have H := consSide_algebra (K := Fin Y.O.k) (Pt := PP) (Pn := ZR) (Pn1 := ZT) (R := XA × (WT × WR))
    (Y := XA × WR) (Ht := (N.G.code t).H) (Wd := N.G.word ts) (Xc := XA)
    (Fin.consEquiv fun _ : Fin (ts.length + 1) => PP).symm
    (fun q b => mergeCoordOn S.outer Y.O (ts.length + 1) cs q b)
    (fun q b => mergeCoordOn S.outer Y.O ts.length (Fin.tail cs) q b) (fun q b => stepOne S.outer Y.O (cs 0) q b)
    (fun q q' => slotPairsPass (FrameChain.pairCarrier S.outer) ts.length q q') hMC
    (fun q c => ∑ g : ZR, ∑ y : XA × WR,
      ((if q.2.1 = y.1 ∧ q.2.2.2 = y.2 then 1 else 0) *
        ∑ w₂ : WT, star ((SPW) (w₂, g) (((CNS).symm q.1).2, q.2.2.1)) *
          (ofEquiv (eI t) * emb t) (((CNS).symm q.1).1, w₂) c.1) *
      (strandListRelPass Y N Sw eI (A := A) Q ts * ((regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts *
        FrameChain.listEmb emb ts) ⊗ₖ ONEA)) ((g, y.1), y.2) c.2)
    (fun q c => strandListRelCodes Y N Sw eI emb (A := A) Q ts ((q.1, q.2.1), q.2.2) c)
    (fun q c => (if q.2.1 = c.2.2.1 ∧ q.2.2.2 = c.2.2.2 then 1 else 0) *
        ∑ w₂ : WT, star ((SPW) (w₂, c.2.1) (((CNS).symm q.1).2, q.2.2.1)) *
          (ofEquiv (eI t) * emb t) (((CNS).symm q.1).1, w₂) c.1)
    (fun q c => if q.2.2.2 = c.2.2 then (E0TA) ((q.1, q.2.2.1), q.2.1) (c.1, c.2.1) else 0)
    (fun q c => star (slotPairsPass (N.newCodeCarrier t) ts.length (c.1, c.2) (q.1, q.2)))
    (fun q c => star (CPT (c.1, c.2) (q.1, q.2)))
    (fun q c => CPT (q.1, q.2) (c.1, c.2))
    (fun f r h ω x' => rfl)
    (fun G U r h g y => (regroup_natural_apply (CNS) (slotPairsPass (FrameChain.pairCarrier S.outer) ts.length)
      (SPW) (ofEquiv (eI t) * emb t) (slotPairsPass (N.newCodeCarrier t) ts.length) hbox G U r h g y).trans
        (Finset.sum_congr rfl fun h' _ => congrArg (fun z => z * _) (hE0 U r h' y)))
    hMN a b (xx, (w, wr)) x' h ω
  refine H.trans ?_
  have V := consSide_vector (fun q b => stepOne S.outer Y.O (cs 0) q b)
    (fun U h' x₁ => (E0TA) ((U, w), xx) (h', x₁))
    (fun q c => star (CPT (c.1, c.2) (q.1, q.2))) (fun q c => CPT (q.1, q.2) (c.1, c.2))
    (fun q b => mergeCoordOn S.outer Y.O ts.length (Fin.tail cs) q b)
    (fun q c => strandListRelCodes Y N Sw eI emb (A := A) Q ts ((q.1, q.2.1), q.2.2) c) a b h wr ω x'
  exact V

/-- **The vector on the coordinates of the first code**: the code crossing the old frame, after the merge of the later
pairs after the passage relative to the later pairs on the coordinates of the later codes. -/
def stepVec (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O) :
    Matrix (Fin Y.O.k × ((N.G.code t).H × XC)) (WR × ((Fin Y.O.k × ((N.G.code t).H × N.G.word ts)) × XC)) ℂ :=
  strandStepVec Y N Sw eI emb (cellLiftLetter Y x) Q t ts cs

/-- **The merge after the code part after the later passage, on the coordinates of the codes**, entrywise: the step
merge of the first pair after the relative passage of `t` after `stepVec` (Lemma 15.17). -/
theorem stepL_apply (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (Gt : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) × (N.G.code t).H)
      ((N.G.code t).H × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ)
    (hT : MatrixPassNatural Gt (Q t) (emb t))
    (hG : ∀ s, ProbeHalfBraid ((N.newCodeCarrier t).pass s)
      ((Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))).pass s) Gt)
    (hΛ : CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    (a : Fin Y.O.k) (w : WT) (xx : XC) (wr : WR) (b : Fin Y.O.k) (h : (N.G.code t).H) (ω : N.G.word ts) (x' : XC) :
    (AMRG * (OGN * (LATER * VCS))) (a, (w, (xx, wr))) ((b, (h, ω)), x') =
      ∑ a₁ : Fin Y.O.k, ∑ U : PP, star (stepOne S.outer Y.O (cs 0) (a₁, U) a) *
        ∑ h' : (N.G.code t).H, ∑ x₁ : XC, (codeRelPass Y N Sw eI x Q t * (E0T)) ((U, xx), w) (h', x₁) *
          stepVec Y N Sw eI emb x Q t ts cs (a₁, (h', x₁)) (wr, ((b, (h, ω)), x')) := by
  kernel_exact strandStepL_apply Y N Sw eI emb (cellLiftLetter Y x) Q t ts cs Gt hT hG hΛ a w xx wr b h ω x'

/-- **The merge after the later passage, on the coordinates of the codes**, entrywise: the step merge of the first
pair after the coordinates of `t` after `stepVec` (Lemma 15.17). -/
theorem stepR_apply (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (t : N.τ) (ts : List N.τ) (cs : Fin (ts.length + 1) → PositionPair S.outer Y.O)
    (hΛ : CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    (a : Fin Y.O.k) (w : WT) (xx : XC) (wr : WR) (b : Fin Y.O.k) (h : (N.G.code t).H) (ω : N.G.word ts) (x' : XC) :
    (AMRG * (LATER * VCS)) (a, (w, (xx, wr))) ((b, (h, ω)), x') =
      ∑ a₁ : Fin Y.O.k, ∑ U : PP, star (stepOne S.outer Y.O (cs 0) (a₁, U) a) *
        ∑ h' : (N.G.code t).H, ∑ x₁ : XC, (E0T) ((U, w), xx) (h', x₁) *
          stepVec Y N Sw eI emb x Q t ts cs (a₁, (h', x₁)) (wr, ((b, (h, ω)), x')) := by
  kernel_exact strandStepR_apply Y N Sw eI emb (cellLiftLetter Y x) Q t ts cs hΛ a w xx wr b h ω x'

end Hcode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
