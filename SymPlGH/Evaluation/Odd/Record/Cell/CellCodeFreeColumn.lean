module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZFreeUnitPair
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeReadColumn
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJWordPointThetaUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJHBridgeRight1
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# A column of the compressed reading of a free input beside a unit (Lemma 15.17)

Lemma 15.17 (the first position map: a vector of the centre on the first host letter beside
the unit of the second), Lemma 15.17 (the tensor rule of the reading at the pair).

For a code `K'` on `X₁ X₂`, a code `K` on `U` and the map `ρ⁻¹ (g ⊗ f₂) : U → X₁ X₂` absorbing the projection of
`K'`, the column `k` of the compressed reading, carried by the isometry of the range of `K'` and read at a pin `t`,
is a sum over the pins of products: the passage of the pins past `X₁` applied to the column of `g` against the
isometry of `K` at `t`, times `f₂` read at the pin (`CellWordCode.embR_codeReadR_freePair`).

A map into the two probe letters, read at the copied point pair, is fixed by the cut of the points returning past the
wire twin (`probeLetters_passBlock_fix`): its realization factors through the range of the probes
(`pairReadAll_comp_probeIncl`), whose reading is fixed by that cut (`probeRange_cut_fix`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

/-- Reassociation of a column through a sum over the pins of products. -/
theorem sum_pinProd_reassoc {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (B : ι → κ → ℂ) (G : κ → μ → ℂ)
    (L : ι → ℂ) (E : μ → ℂ) :
    ∑ w, (∑ x, (∑ a', B x a' * G a' w) * L x) * E w = ∑ x, (∑ a', B x a' * ∑ w, G a' w * E w) * L x := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun w _ => ?_
  ring

/-- A sum fixed by a cut, times a common factor. -/
theorem sum_fix_mul {κ : Type} [Fintype κ] (B P R : κ → ℂ) (r G : ℂ) (hB : ∀ a, B a = P a)
    (hfix : ∑ a, P a * R a = r) : ∑ a, B a * (R a * G) = r * G := by
  rw [← hfix, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [hB a, mul_assoc]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF

namespace CellWordCode

variable {Y} {X₁ X₂ U : Detectors.Alpha.AWords (LObjY)} {e' : X₁ ⊗ X₂ ⟶ X₁ ⊗ X₂}
  {mu' : (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ X₁ ⊗ X₂} {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₁ ⊗ X₂}
  (K' : CellWordCode Y (X₁ ⊗ X₂) e' mu' u') {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

set_option maxHeartbeats 1600000 in
/-- **A column of the compressed reading of a free input beside a unit, read at a pin** (Lemma 15.17): for
`f = ρ⁻¹ (g ⊗ f₂)` absorbing the projection of `K'`,
`Σ_y E'((t, a, b), y) f(y, k) = Σ_x (Σ_a' B_(x t)(a, a') Σ_w g(t, a' | t, w) E((t, w), k)) f₂(x)(b)`. -/
theorem embR_codeReadR_freePair {f : U ⟶ X₁ ⊗ X₂} {g : U ⟶ X₁}
    {f₂ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₂} (hg : g.hom ∈ (EActY).actual) (hf₂ : f₂.hom ∈ (EActY).actual)
    (hf0 : f = (ρ_ U).inv ≫ (g ⊗ₘ f₂)) (hef : f ≫ e' = f) (t : oneSlotPt S)
    (a : Fine.wordTy (YB) ((CBaseY) X₁)) (b : Fine.wordTy (YB) ((CBaseY) X₂)) (k : K.codeR.H) :
    ∑ y, K'.embR (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) y *
        codeReadR Y K K' f y k =
      ∑ x, (∑ a', passageBlock (cellPairPassMat Y X₁) x t a a' *
        ∑ w, pairReadAll Y g (t, a') (t, cellKeptEquiv Y U w) * K.embR (t, w) k) * unitLegL Y f₂ x b := by
  subst hf0
  have hT : (g ⊗ₘ f₂).hom ∈ (EActY).actual := actual_tensorHom_cell Y hg hf₂
  have hf : ((ρ_ U).inv ≫ (g ⊗ₘ f₂)).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ActualClass.rightUnitor_inv_mem _) hT
  have e1 := congrFun (congrFun (embR_codeReadR K K' hf hef)
    (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b)))) k
  rw [Matrix.mul_apply, Matrix.mul_apply] at e1
  refine e1.trans ?_
  rw [Fintype.sum_prod_type]
  have h0 : ∀ s, s ≠ t → ∑ w, rhat Y ((ρ_ U).inv ≫ (g ⊗ₘ f₂))
      (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) (s, w) * K.embR (s, w) k = 0 :=
    fun s hs => Finset.sum_eq_zero fun w _ => by
      rw [rhat_opened_pinDiag hf _ (s, w) (Ne.symm hs), zero_mul]
  rw [Fintype.sum_eq_single t h0]
  have h1 : ∀ w, rhat Y ((ρ_ U).inv ≫ (g ⊗ₘ f₂))
      (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) (t, w) =
      ∑ x, (∑ a', passageBlock (cellPairPassMat Y X₁) x t a a' * pairReadAll Y g (t, a') (t, cellKeptEquiv Y U w)) *
        unitLegL Y f₂ x b := fun w => by
    have hr : rhat Y ((ρ_ U).inv ≫ (g ⊗ₘ f₂))
        (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) (t, w) =
        pairReadAll Y ((ρ_ U).inv ≫ (g ⊗ₘ f₂)) (t, cellKeptEquiv Y (X₁ ⊗ X₂)
          ((cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b)))) (t, cellKeptEquiv Y U w) := rfl
    rw [Equiv.apply_symm_apply] at hr
    exact hr.trans (pairReadAll_freePair Y hg hf₂ t a b (cellKeptEquiv Y U w))
  refine (Finset.sum_congr rfl fun w _ => congrArg (· * K.embR (t, w) k) (h1 w)).trans ?_
  exact sum_pinProd_reassoc (fun x a' => passageBlock (cellPairPassMat Y X₁) x t a a')
    (fun a' w => pairReadAll Y g (t, a') (t, cellKeptEquiv Y U w)) (fun x => unitLegL Y f₂ x b)
    (fun w => K.embR (t, w) k)

end CellWordCode

set_option maxHeartbeats 1600000 in
/-- **The realization of the probes in their wire twin reads as the identity of the probes.** -/
theorem pairReadAll_probeIncl : pairReadAll Y (probeIncl Y) = pairReadAll Y (𝟙 (probeLetters)) := by
  unfold pairReadAll cellLastRead
  conv_lhs => rw [realize_probeIncl Y]
  rfl

/-- **A map into the two probe letters reads as its composite with the realization of the probes.** -/
theorem pairReadAll_comp_probeIncl {U : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ (probeLetters)}
    (hg : g.hom ∈ (EActY).actual) : pairReadAll Y (g ≫ probeIncl Y) = pairReadAll Y g := by
  have h1 := pairReadAll_comp Y hg (probeIncl_actual Y)
  have h2 := pairReadAll_comp Y hg ((EActY).id_mem _)
  rw [pairReadAll_probeIncl Y] at h1
  exact h1.trans ((congrArg (fun z => pairReadAll Y z) (Category.comp_id g)).symm.trans h2).symm

set_option maxHeartbeats 1600000 in
/-- **A map into the two probe letters, read at the copied point pair, is fixed by the cut of the points returning
past the wire twin** (for Lemma 15.17): it factors through the range of the probes, whose reading is fixed by
that cut. -/
theorem probeLetters_passBlock_fix {U : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ (probeLetters)}
    (hg : g.hom ∈ (EActY).actual) (a : Fine.wordTy (YB) ((CBaseY) (XW))) (w : Fine.wordTy (YB) ((CBaseY) U)) :
    ∑ a', passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S) a a' *
        pairReadAll Y g (cellPairPt S, a') (cellPairPt S, w) = pairReadAll Y g (cellPairPt S, a) (cellPairPt S, w) := by
  have hg' : (g ≫ probeIncl Y).hom ∈ (EActY).actual := (EActY).comp_mem hg (probeIncl_actual Y)
  have hR : (g ≫ probeIncl Y) ≫ probeRange Y = g ≫ probeIncl Y := by
    show (g ≫ probeIncl Y) ≫ ((AWY).adjoint (probeIncl Y) ≫ probeIncl Y) = g ≫ probeIncl Y
    rw [Category.assoc, ← Category.assoc (probeIncl Y), probeIncl_iso Y, Category.id_comp]
  have hc : pairReadAll Y (g ≫ probeIncl Y) = pairReadAll Y (probeRange Y) * pairReadAll Y (g ≫ probeIncl Y) := by
    rw [← pairReadAll_comp Y hg' (probeRange_actual Y), hR]
  have hF : ∀ x, pairReadAll Y g (cellPairPt S, x) (cellPairPt S, w) =
      ∑ c, (cellPtRead Y).rd (probeRange Y) (cellPairPt S, x) (cellPairPt S, c) *
        pairReadAll Y (g ≫ probeIncl Y) (cellPairPt S, c) (cellPairPt S, w) := fun x => by
    rw [← pairReadAll_comp_probeIncl Y hg]
    have e := congrFun (congrFun hc (cellPairPt S, x)) (cellPairPt S, w)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    rw [Fintype.sum_eq_single (cellPairPt S) (fun s hs => Finset.sum_eq_zero fun c _ => by
      rw [pairReadAll_pinDiag Y (probeRange_actual Y) (Ne.symm hs), zero_mul])] at e
    exact e
  simp only [hF, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact sum_fix_mul (fun a' => passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S) a a')
    (fun a' => (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) a a')
    (fun a' => (cellPtRead Y).rd (probeRange Y) (cellPairPt S, a') (cellPairPt S, c))
    ((cellPtRead Y).rd (probeRange Y) (cellPairPt S, a) (cellPairPt S, c))
    (pairReadAll Y (g ≫ probeIncl Y) (cellPairPt S, c) (cellPairPt S, w))
    (fun a' => cellPairPassMat_block_eq_passCut Y a a') (probeRange_cut_fix Y a c)

set_option maxHeartbeats 800000 in
/-- **The reading of a composite at one pin** is the product of the readings at that pin. -/
theorem pairReadAll_comp_pin {U V W : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ V} {g : V ⟶ W}
    (hf : f.hom ∈ (EActY).actual) (hg : g.hom ∈ (EActY).actual) (t : oneSlotPt S)
    (a : Fine.wordTy (YB) ((CBaseY) W)) (c : Fine.wordTy (YB) ((CBaseY) U)) :
    pairReadAll Y (f ≫ g) (t, a) (t, c) = ∑ v, pairReadAll Y g (t, a) (t, v) * pairReadAll Y f (t, v) (t, c) := by
  have e := congrFun (congrFun (pairReadAll_comp Y hf hg) (t, a)) (t, c)
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
  rw [Fintype.sum_eq_single t (fun s' hs' => Finset.sum_eq_zero fun v _ => by
    rw [pairReadAll_pinDiag Y hg (Ne.symm hs'), zero_mul])] at e
  exact e

namespace CellWordCode

variable {Y} {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}

set_option maxHeartbeats 800000 in
/-- **The projection of a code, read at a pin, fixes the columns of the isometry of its range.** -/
theorem embR_proj_col (K : CellWordCode Y U e mu u) (t : oneSlotPt S) (v : Fine.wordTy (YB) ((CBaseY) U))
    (k : K.codeR.H) :
    ∑ w, pairReadAll Y e (t, v) (t, cellKeptEquiv Y U w) * K.embR (t, w) k =
      K.embR (t, (cellKeptEquiv Y U).symm v) k := by
  have hre : rhat Y e * K.embR = K.embR := by
    rw [← K.embR_range, Matrix.mul_assoc, K.embR_iso, Matrix.mul_one]
  have e1 := congrFun (congrFun hre (t, (cellKeptEquiv Y U).symm v)) k
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at e1
  rw [Fintype.sum_eq_single t (fun s' hs' => Finset.sum_eq_zero fun w _ => by
    rw [rhat_opened_pinDiag K.he _ (s', w) (Ne.symm hs'), zero_mul])] at e1
  refine Eq.trans ?_ e1
  refine Finset.sum_congr rfl fun w _ => ?_
  have hr : rhat Y e (t, (cellKeptEquiv Y U).symm v) (t, w) =
      pairReadAll Y e (t, cellKeptEquiv Y U ((cellKeptEquiv Y U).symm v)) (t, cellKeptEquiv Y U w) := rfl
  rw [Equiv.apply_symm_apply] at hr
  rw [hr]

end CellWordCode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
