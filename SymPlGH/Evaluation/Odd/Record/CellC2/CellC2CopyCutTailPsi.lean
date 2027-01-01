module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutConsNt
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutConsSide
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The range condition of the tail of the cut with its explicit factor (Lemma 15.17)

Lemma 15.17 (the merges one pair at a time, the later pairs crossing the first code),
Lemma 13.19.

* `stepOne_sum`: the step merges of one pair are complete;
* `copyCut_tailRangeExplicit`: **the range condition of the tail of the cut with its explicit right factor**: the
  merge `κ_y` of the pair of `t` at `y` beside the isometry of `t`, passed through the word of `t`, the input of
  `hv_of_range`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false
namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

section StepSum

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- **The step merges of one pair are complete**: `∑_x stepOne_x stepOne_xᴴ = 1`. -/
theorem stepOne_sum : ∑ x : PositionPair F O, stepOne F O x * (stepOne F O x)ᴴ = 1 := by
  have hx : ∀ (x : PositionPair F O) (a a' : Fin O.k) (q q' : F.X false × F.X true),
      (stepCoord F O 0 x * (stepCoord F O 0 x)ᴴ) (a, fun _ => q) (a', fun _ => q') =
        (stepOne F O x * (stepOne F O x)ᴴ) (a, q) (a', q') := by
    intro x a a' q q'
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_unique, conjTranspose_apply, conjTranspose_apply, stepCoord_apply_zero, stepCoord_apply_zero]
  ext ⟨a, q⟩ ⟨a', q'⟩
  have h := congrFun (congrFun (stepCoord_sum F O 0) (a, fun _ => q)) (a', fun _ => q')
  rw [Matrix.sum_apply] at h
  simp only [hx] at h
  rw [Matrix.sum_apply, h, Matrix.one_apply, Matrix.one_apply]
  have e : ((a, fun _ : Fin 1 => q) = (a', fun _ : Fin 1 => q')) ↔ ((a, q) = (a', q')) := by
    constructor
    · intro hh
      simp only [Prod.mk.injEq] at hh ⊢
      exact ⟨hh.1, congrFun hh.2 0⟩
    · intro hh
      simp only [Prod.mk.injEq] at hh ⊢
      exact ⟨hh.1, by rw [hh.2]⟩
  by_cases hh : (a, q) = (a', q')
  · simp only [eq_true (e.mpr hh), eq_true hh, ite_true]
  · simp only [eq_false (mt e.mp hh), eq_false hh, ite_false]

end StepSum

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
local notation "XCA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "ONEA" => (1 : Matrix XCA XCA ℂ)

set_option hygiene false in
local notation "VRA" => strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)

set_option hygiene false in
local notation "VTA" => strandListPresentProj Y N Sw e (t :: ts) * (listCodesIncl Y N Sw eI emb (t :: ts) ⊗ₖ ONEA)

/-- **The range condition of the tail of the cut, with its explicit right factor**: the merge of the pair of `t` at
`y` beside the isometry of `t`, passed through the word of `t`. -/
theorem strandCopyCut_tailRangeExplicit {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (t : N.τ) (ts : List N.τ) (y : PositionPair S.outer Y.O) :
    passInMat (successiveCablePassage (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) Y.O.sort Y.O.res.ι)
        (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length)) (WR × XCA) *
      ((((stepCoord S.outer Y.O ts.length y ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ ONEA) * (VTA)).submatrix
        (((Equiv.refl (Fin Y.O.k × ZR)).prodCongr ((Equiv.prodAssoc WT WR XCA).symm.trans
          ((Equiv.refl WTT).symm.prodCongr (Equiv.refl XCA)))).trans
            (Equiv.prodAssoc (Fin Y.O.k × ZR) WTT XCA).symm) id) =
      ((1 : Matrix WT WT ℂ) ⊗ₖ (VRA).submatrix (Equiv.prodAssoc (Fin Y.O.k × ZR) WR XCA).symm id) *
        Matrix.of (fun (r : WT × ((Fin Y.O.k × N.G.word ts) × XCA)) (q : (Fin Y.O.k × N.G.word (t :: ts)) × XCA) =>
          (∑ a' : Fin Y.O.k, ∑ p : PP, ∑ i : WT,
            S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) Y.O.sort Y.O.res.ι (r.1, r.2.1.1) (a', i) *
              star (stepOne S.outer Y.O y (q.1.1, p) a') * (ofEquiv (eI t) * emb t) (p, i) q.1.2.1) *
            ((if r.2.1.2 = q.1.2.2 then 1 else 0) * (if r.2.2 = q.2 then 1 else 0))) := by
  have hBt := (adjoinedPass_unitary S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length).2
  rw [adjoinedPass_eq_successive] at hBt
  have hSp := (slotPairsPass_unitary (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length).2
  have hS := adjoinedPass_stepCoord S.outer Y.O (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t))
    (t :: ts))) ts.length y
  rw [adjoinedPass_eq_successive, adjoinedPass_eq_successive] at hS
  have hS' := adjoinedPass_adjoint_stepCoord S.outer Y.O (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t))
    (t :: ts))) ts.length y
  rw [adjoinedPass_eq_successive, adjoinedPass_eq_successive] at hS'
  have hM := stepCoord_adjoint_mergedMap S.outer Y.O ts.length y ((CTY) e)
  have hB0 : successiveCablePassage (S.outer.compPass ((Fine.wordCar (PcY) ((CBaseY) (Sw t))).tensor
        (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts))) Y.O.sort Y.O.res.ι)
        (slotPairsPass ((Fine.wordCar (PcY) ((CBaseY) (Sw t))).tensor
          (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts))) ts.length) =
      successiveCarrierPassage (successiveCablePassage (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t)))
          Y.O.sort Y.O.res.ι) (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length))
        (listCellPass Y N Sw ts) := by
    rw [CodeFamily.compPass_tensor Y.O.res, slotPairsPass_tensor, ← successiveCarrierPassage_successiveCablePassage]
  have hreg : regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI (t :: ts) * FrameChain.listEmb emb (t :: ts) =
      regroupStep Y N Sw t ts * ((ofEquiv (eI t) * emb t) ⊗ₖ
        (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts * FrameChain.listEmb emb ts)) := by
    rw [regroupMat_cons Y N Sw eI t ts]
    exact (Matrix.mul_assoc _ _ _).trans (congrArg (fun M => regroupStep Y N Sw t ts * M)
      (mul_kronecker_mul (ofEquiv (eI t)) (emb t) (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts)
        (FrameChain.listEmb emb ts)).symm)
  have hΛ1 := congrArg (fun M => ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ M).submatrix (Equiv.prodAssoc _ _ _) id)
    hreg
  exact copyCutRange_algebra (T := Fin Y.O.k) (P := S.outer.X false × S.outer.X true) (Wt := WT) (Wr := WR)
    (X := XCA) (W := WTT) ts.length (Equiv.refl WTT) (listCellPass Y N Sw (t :: ts))
    (successiveCablePassage (S.outer.compPass (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t))
      (t :: ts))) Y.O.sort Y.O.res.ι) (slotPairsPass (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t))
        (t :: ts))) ts.length))
    (listCellPass Y N Sw ts) (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) Y.O.sort Y.O.res.ι)
    (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length) hSp hBt (stepOne S.outer Y.O y)
    (stepCoord S.outer Y.O ts.length y)
    (stepCoord_apply_spectators S.outer Y.O ts.length y)
    (mergedMap (mergeCoordOn S.outer Y.O (ts.length + 1)) ((CTY) e))
    (mergedMap (mergeCoordOn S.outer Y.O ts.length) ((CTY) e)) hS hS' hM
    (fun w f f' w' => congrFun (congrFun hB0 (w, f)) (f', w')) (regroupStep Y N Sw t ts)
    (fun g w p w0 z v => regroupStep_entry ts.length (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length)
      g w p w0 z v)
    (ofEquiv (eI t) * emb t) (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts * FrameChain.listEmb emb ts)
    (listCodesIncl Y N Sw eI emb (t :: ts)) hΛ1 (listCodesIncl Y N Sw eI emb ts) rfl (VTA) rfl (VRA) rfl

/-- **The range condition of the tail of the cut, with its explicit right factor**: the merge of the pair of `t` at
`y` beside the isometry of `t`, passed through the word of `t`. -/
theorem copyCut_tailRangeExplicit (x : Bool) (t : N.τ) (ts : List N.τ) (y : PositionPair S.outer Y.O) :
    passInMat (successiveCablePassage (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) Y.O.sort Y.O.res.ι)
        (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length)) (WR × XC) *
      ((((stepCoord S.outer Y.O ts.length y ⊗ₖ (1 : Matrix WTT WTT ℂ))ᴴ ⊗ₖ ONEX) * (VTT)).submatrix
        (((Equiv.refl (Fin Y.O.k × ZR)).prodCongr ((Equiv.prodAssoc WT WR XC).symm.trans
          ((Equiv.refl WTT).symm.prodCongr (Equiv.refl XC)))).trans
            (Equiv.prodAssoc (Fin Y.O.k × ZR) WTT XC).symm) id) =
      ((1 : Matrix WT WT ℂ) ⊗ₖ (VRR).submatrix (Equiv.prodAssoc (Fin Y.O.k × ZR) WR XC).symm id) *
        Matrix.of (fun (r : WT × ((Fin Y.O.k × N.G.word ts) × XC)) (q : (Fin Y.O.k × N.G.word (t :: ts)) × XC) =>
          (∑ a' : Fin Y.O.k, ∑ p : PP, ∑ i : WT,
            S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) Y.O.sort Y.O.res.ι (r.1, r.2.1.1) (a', i) *
              star (stepOne S.outer Y.O y (q.1.1, p) a') * (ofEquiv (eI t) * emb t) (p, i) q.1.2.1) *
            ((if r.2.1.2 = q.1.2.2 then 1 else 0) * (if r.2.2 = q.2 then 1 else 0))) := by
  kernel_exact strandCopyCut_tailRangeExplicit Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) t ts y

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
