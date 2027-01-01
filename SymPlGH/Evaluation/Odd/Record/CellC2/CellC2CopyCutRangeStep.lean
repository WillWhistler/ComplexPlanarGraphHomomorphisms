module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutHV
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutRangeE
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized projection preserves the range of the codes at every list of codes (Section 15)

Lemma 15.17 (the merge of the pair of a code carries the right action; the merges one pair
at a time, the later pairs crossing the first code), Lemma 15.16 (the projection rule).

* `range_of_slices`, `range_self_of_iso`, `range_cons_algebra` (matrix algebra): a matrix whose slices over the old
  frame lie in the range of `Λ ⊗ 1` lies in the range of `(1 ⊗ Λ) ⊗ 1`; the slices given by the cons decomposition,
  with the later projection in the range of its codes, lie in the range of the regrouped codes;
* `RNatCell.listPresentProj_range_step`: **the range condition at `t :: ts` from the range condition at `ts`**: the
  realized projection at `t :: ts` on the codes is, after the regrouping step, the code `t` beside the crossed-out
  projection at `ts`, which lies in the range of the codes of `ts`;
* `RNatCell.listPresentProj_range_nil`, `RNatCell.listPresentProj_range`: **`P_R,ts (Λ_ts ⊗ 1) = (Λ_ts ⊗ 1) P′_ts`
  for every list of codes `ts`** (hRangeE).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency.types false
namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

section RangeStepAlgebra

variable {T Z W X Hc C : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
  [Fintype X] [DecidableEq X] [Fintype Hc] [DecidableEq Hc] [Fintype C]

/-- **A matrix whose slices at every index of the old frame lie in the range of `Λ ⊗ 1`** lies in the range of
`(1 ⊗ Λ) ⊗ 1`, with the slices of the factor gathered. -/
theorem range_of_slices (Lc : Matrix (Z × W) Hc ℂ) (V : Matrix (((T × Z) × W) × X) C ℂ)
    (M : Matrix ((T × Hc) × X) C ℂ)
    (h : ∀ a, (Matrix.of fun (q : (Z × W) × X) (c : C) => V (((a, q.1.1), q.1.2), q.2) c) =
      (Lc ⊗ₖ (1 : Matrix X X ℂ)) * Matrix.of fun (q : Hc × X) (c : C) => M ((a, q.1), q.2) c) :
    V = ((((1 : Matrix T T ℂ) ⊗ₖ Lc).submatrix (Equiv.prodAssoc T Z W) id) ⊗ₖ (1 : Matrix X X ℂ)) * M := by
  ext ⟨⟨⟨a, z⟩, w⟩, xc⟩ c
  have e := congrFun (congrFun (h a) ((z, w), xc)) c
  simp only [Matrix.of_apply] at e
  rw [e]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, id, Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

/-- A matrix in the range of an isometry is the isometry after its compression. -/
theorem range_self_of_iso {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (L : Matrix A B ℂ)
    (V : Matrix A C ℂ) (M : Matrix B C ℂ) (hL : Lᴴ * L = 1) (hV : V = L * M) : V = L * (Lᴴ * V) := by
  rw [hV, ← Matrix.mul_assoc Lᴴ, hL, Matrix.one_mul]

variable {A Zr Wr H Hr : Type} [Fintype A] [DecidableEq A] [Fintype Zr] [DecidableEq Zr] [Fintype Wr]
  [DecidableEq Wr] [Fintype H] [DecidableEq H] [Fintype Hr] [DecidableEq Hr]

/-- **The range step of the cons decomposition** (matrix algebra): when the slices of `V`, regrouped by a unitary
`Rg`, are `λ` beside the crossed-out projection built from `VR`, and `VR` lies in the range of `(1 ⊗ Λr) ⊗ 1`,
then `V` lies in the range of `(1 ⊗ Rg (λ ⊗ Λr)) ⊗ 1`. -/
theorem range_cons_algebra (Rg : Matrix (Z × W) (A × (Zr × Wr)) ℂ) (hRg : Rg * Rgᴴ = 1)
    (lam : Matrix A H ℂ) (Lr : Matrix (Zr × Wr) Hr ℂ)
    (V : Matrix (((T × Z) × W) × X) ((T × (H × Hr)) × X) ℂ)
    (VR : Matrix (((T × Zr) × Wr) × X) ((T × Hr) × X) ℂ)
    (PIT : Matrix (H × T) (T × H) ℂ) (PR : Matrix ((T × Hr) × X) ((T × Hr) × X) ℂ)
    (hIH : VR = ((((1 : Matrix T T ℂ) ⊗ₖ Lr).submatrix (Equiv.prodAssoc T Zr Wr) id) ⊗ₖ
      (1 : Matrix X X ℂ)) * PR)
    (hv : ∀ a', (Rg ⊗ₖ (1 : Matrix X X ℂ))ᴴ *
        (Matrix.of fun (q : (Z × W) × X) (c : (T × (H × Hr)) × X) => V (((a', q.1.1), q.1.2), q.2) c) =
      ((lam ⊗ₖ (1 : Matrix ((Zr × Wr) × X) ((Zr × Wr) × X) ℂ)) *
        (Matrix.of fun (p : H × ((Zr × Wr) × X)) (c : (T × (H × Hr)) × X) =>
          ∑ h₃ : H, ∑ b₅ : T, star (PIT (h₃, b₅) (a', p.1)) *
            ∑ b'' : T, VR (((b₅, p.2.1.1), p.2.1.2), p.2.2) ((b'', c.1.2.2), c.2) *
              PIT (h₃, b'') (c.1.1, c.1.2.1))).submatrix (Equiv.prodAssoc A (Zr × Wr) X) id) :
    V = ((((1 : Matrix T T ℂ) ⊗ₖ (Rg * (lam ⊗ₖ Lr))).submatrix (Equiv.prodAssoc T Z W) id) ⊗ₖ
      (1 : Matrix X X ℂ)) * Matrix.of fun (p : (T × (H × Hr)) × X) (c : (T × (H × Hr)) × X) =>
        ∑ h₃ : H, ∑ b₅ : T, star (PIT (h₃, b₅) (p.1.1, p.1.2.1)) *
          ∑ b'' : T, PR ((b₅, p.1.2.2), p.2) ((b'', c.1.2.2), c.2) * PIT (h₃, b'') (c.1.1, c.1.2.1) := by
  refine range_of_slices _ V _ fun a => ?_
  have hu : (Rg ⊗ₖ (1 : Matrix X X ℂ)) * (Rg ⊗ₖ (1 : Matrix X X ℂ))ᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hRg, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hs : ((Rg * (lam ⊗ₖ Lr)) ⊗ₖ (1 : Matrix X X ℂ)) =
      (Rg ⊗ₖ (1 : Matrix X X ℂ)) * ((lam ⊗ₖ Lr) ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hsl : (Matrix.of fun (q : (Z × W) × X) (c : (T × (H × Hr)) × X) => V (((a, q.1.1), q.1.2), q.2) c) =
      (Rg ⊗ₖ (1 : Matrix X X ℂ)) * ((Rg ⊗ₖ (1 : Matrix X X ℂ))ᴴ *
        (Matrix.of fun (q : (Z × W) × X) (c : (T × (H × Hr)) × X) => V (((a, q.1.1), q.1.2), q.2) c)) := by
    rw [← Matrix.mul_assoc, hu, Matrix.one_mul]
  rw [hsl, hs, Matrix.mul_assoc, hv a]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  subst hIH
  ext ⟨⟨α, zr, wr⟩, xc⟩ ⟨⟨b, h, hr⟩, xc'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_apply, id, Matrix.one_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  refine Finset.sum_congr rfl fun h' _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x₃ _ => ?_
  ring

end RangeStepAlgebra

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.EActY

section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))

open scoped Notation.XC Notation.WT_WR_etc Notation.PP Notation.ZR_ZT Notation.ONEX Notation.ONEW Notation.ONEWT

variable (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)
open scoped Notation.VTT_VRR_etc

open scoped Notation.LObjY

set_option hygiene false in
local notation "XA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "ONEA" => (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)

set_option hygiene false in
local notation "VRRA" => strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)

set_option hygiene false in
local notation "VTTA" => strandListPresentProj Y N Sw e (t :: ts) * (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEA)

/-- **The range condition at `t :: ts` from the range condition at `ts`** (Lemma 15.17): when the realized
projection at `ts` on the codes lies in the range of the codes of `ts`, so does the realized projection at `t :: ts`
on the codes of `t :: ts`. -/
theorem strandListPresentProj_range_step (hemb : ∀ t, (emb t)ᴴ * emb t = 1) {A : Detectors.Alpha.AWords (LObjY)}
    (e : A ⟶ A) (ha : e.hom ∈ (EActY).actual) (t : N.τ) (ts : List N.τ)
    (hΛ : CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    (hIH : VRRA = (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA) * strandListOldProjR Y N Sw eI emb e ts) :
    VTTA = (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEA) * strandListOldProjR Y N Sw eI emb e (t :: ts) := by
  have hv := fun a' => strandCutDec_hV Y N Sw eI emb e ha t ts hΛ a'
  have eR : ((PP × WT) × (ZR × WR)) ≃ (ZT × (WT × WR)) :=
    ((((Fin.consEquiv fun _ : Fin (ts.length + 1) => PP).symm.prodCongr (Equiv.refl (WT × WR))).trans
      (Equiv.prodAssoc PP ZR (WT × WR))).trans ((Equiv.refl PP).prodCongr ((Equiv.prodAssoc ZR WT WR).symm.trans
        (((Equiv.prodComm ZR WT).prodCongr (Equiv.refl WR)).trans (Equiv.prodAssoc WT ZR WR))))).trans
      (Equiv.prodAssoc PP WT (ZR × WR)).symm |>.symm
  have hRg := (Matrix.mul_eq_one_comm_of_equiv eR).mp (regroupStep_unitary Y N Sw t ts)
  have hV := range_cons_algebra (regroupStep Y N Sw t ts) hRg (ofEquiv (eI t) * emb t)
    (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts * FrameChain.listEmb emb ts) (VTTA) (VRRA) (PIT)
    (strandListOldProjR Y N Sw eI emb e ts) hIH hv
  have hΛeq : regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI (t :: ts) * FrameChain.listEmb emb (t :: ts) =
      regroupStep Y N Sw t ts * ((ofEquiv (eI t) * emb t) ⊗ₖ
        (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts * FrameChain.listEmb emb ts)) := by
    rw [Matrix.mul_kronecker_mul, ← Matrix.mul_assoc]
    rfl
  have hiso : (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEA)ᴴ * (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEA) =
      1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Y.listCodesIncl_iso N Sw eI emb hemb (t :: ts), Matrix.one_mul, Matrix.one_kronecker_one]
  rw [← hΛeq] at hV
  have h := range_self_of_iso (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEA) (VTTA) _ hiso hV
  refine h.trans (congrArg _ ?_)
  rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_assoc]

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
/-- The range condition at no codes: the coordinates of no codes are a unitary. -/
theorem strandListPresentProj_range_nil (hemb : ∀ t, (emb t)ᴴ * emb t = 1) {A : Detectors.Alpha.AWords (LObjY)}
    (e : A ⟶ A) :
    strandListPresentProj Y N Sw e [] * (listCodesIncl Y N Sw eI emb [] ⊗ₖ ONEA) =
      (listCodesIncl Y N Sw eI emb [] ⊗ₖ ONEA) * strandListOldProjR Y N Sw eI emb e [] := by
  have eN : ((Fin Y.O.k × (Fin ([] : List N.τ).length → PP)) ×
      Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ([] : List N.τ))) ≃ (Fin Y.O.k × N.G.word []) :=
    (Equiv.prodUnique (Fin Y.O.k) (Fin 0 → PP)).prodCongr (Equiv.refl Unit)
  have hu := (Matrix.mul_eq_one_comm_of_equiv eN.symm).mp (Y.listCodesIncl_iso N Sw eI emb hemb [])
  have hu' : (listCodesIncl Y N Sw eI emb [] ⊗ₖ ONEA) * (listCodesIncl Y N Sw eI emb [] ⊗ₖ ONEA)ᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hu, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hc : (listCodesIncl Y N Sw eI emb [] ⊗ₖ ONEA)ᴴ = (listCodesIncl Y N Sw eI emb [])ᴴ ⊗ₖ ONEA := by
    rw [conjTranspose_kronecker, conjTranspose_one]
  rw [strandListOldProjR, ← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu', Matrix.one_mul]

/-- **The realized projection preserves the range of the codes** (hRangeE; Lemmas 15.16 and 15.17):
`P_R,ts (Λ_ts ⊗ 1) = (Λ_ts ⊗ 1) P′_ts` for every list of codes `ts`. -/
theorem strandListPresentProj_range (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hΛ : ∀ t, CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (ha : e.hom ∈ (EActY).actual) (ts : List N.τ) :
    strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA) =
      (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA) * strandListOldProjR Y N Sw eI emb e ts := by
  induction ts with
  | nil => exact Y.strandListPresentProj_range_nil N Sw eI emb hemb e
  | cons t ts ih => exact Y.strandListPresentProj_range_step N Sw eI emb hemb e ha t ts (hΛ t) ih

/-- **The range condition at `t :: ts` from the range condition at `ts`** (Lemma 15.17): when the realized
projection at `ts` on the codes lies in the range of the codes of `ts`, so does the realized projection at `t :: ts`
on the codes of `t :: ts`. -/
theorem listPresentProj_range_step (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (x : Bool) (t : N.τ) (ts : List N.τ)
    (hΛ : CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    (hIH : VRR = (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEX) * listOldProjR Y N Sw eI emb x ts) :
    VTT = (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEX) * listOldProjR Y N Sw eI emb x (t :: ts) := by
  kernel_exact strandListPresentProj_range_step Y N Sw eI emb hemb (𝟙 (cellLiftLetter Y x)) ((EActY).id_mem _) t ts hΛ hIH

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
/-- The range condition at no codes: the coordinates of no codes are a unitary. -/
theorem listPresentProj_range_nil (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (x : Bool) :
    listPresentProj Y N Sw x [] * (listCodesIncl Y N Sw eI emb [] ⊗ₖ ONEX) =
      (listCodesIncl Y N Sw eI emb [] ⊗ₖ ONEX) * listOldProjR Y N Sw eI emb x [] := by
  kernel_exact strandListPresentProj_range_nil Y N Sw eI emb hemb (𝟙 (cellLiftLetter Y x))

/-- **The realized projection preserves the range of the codes** (hRangeE; Lemmas 15.16 and 15.17):
`P_R,ts (Λ_ts ⊗ 1) = (Λ_ts ⊗ 1) P′_ts` for every list of codes `ts`. -/
theorem listPresentProj_range (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hΛ : ∀ t, CodeFamily.Carrier.Hom (N.newCodeCarrier t)
      ((FrameChain.pairCarrier S.outer).tensor (Fine.wordCar (PcY) ((CBaseY) (Sw t)))) (ofEquiv (eI t) * emb t))
    (x : Bool) (ts : List N.τ) :
    listPresentProj Y N Sw x ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEX) =
      (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEX) * listOldProjR Y N Sw eI emb x ts := by
  kernel_exact strandListPresentProj_range Y N Sw eI emb hemb hΛ (𝟙 (cellLiftLetter Y x)) ((EActY).id_mem _) ts

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
