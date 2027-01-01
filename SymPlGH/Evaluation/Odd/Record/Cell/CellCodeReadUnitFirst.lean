module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadUnitFirst
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# CellCodeReadUnitFirst

The compressed right column (Lemma 15.17): the compressed reading of a map with the unit in the first
factor, read at a pin, is the unit reading times the compressed column of the second factor
(`CellWordCode.embR_codeReadR_unitFirst`).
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
namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY
namespace CellWordCode

variable {Y} {X₁ X₂ U : Detectors.Alpha.AWords (LObjY)} {e' : X₁ ⊗ X₂ ⟶ X₁ ⊗ X₂}
  {mu' : (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ X₁ ⊗ X₂} {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₁ ⊗ X₂}
  (K' : CellWordCode Y (X₁ ⊗ X₂) e' mu' u') {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

set_option maxHeartbeats 4500000 in
/-- The range embedding of the code read with the unit in the first factor. -/
theorem embR_codeReadR_unitFirst {f : U ⟶ X₁ ⊗ X₂} {g : U ⟶ X₂}
    {v : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₁}
    (hv : v.hom ∈ (EActY).actual) (hg : g.hom ∈ (EActY).actual)
    (hf0 : f = (λ_ U).inv ≫ (v ⊗ₘ g)) (hef : f ≫ e' = f) (t : oneSlotPt S)
    (hfix : ∀ a, ∑ c, passageBlock (cellPairPassMat Y X₁) t t a c *
          pairReadAll Y v (t, c) (t, ()) = pairReadAll Y v (t, a) (t, ()))
    (a : Fine.wordTy (YB) ((CBaseY) X₁)) (b : Fine.wordTy (YB) ((CBaseY) X₂)) (k : K.codeR.H) :
    ∑ y, K'.embR (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) y *
        codeReadR Y K K' f y k =
      pairReadAll Y v (t, a) (t, ()) *
        ∑ w, pairReadAll Y g (t, b) (t, cellKeptEquiv Y U w) * K.embR (t, w) k := by
  subst hf0
  have hT : (v ⊗ₘ g).hom ∈ (EActY).actual := actual_tensorHom_cell Y hv hg
  have hf : ((λ_ U).inv ≫ (v ⊗ₘ g)).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ActualClass.leftUnitor_inv_mem _) hT
  have e1 := congrFun (congrFun (embR_codeReadR K K' hf hef)
    (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b)))) k
  rw [Matrix.mul_apply, Matrix.mul_apply] at e1
  refine e1.trans ?_
  rw [Fintype.sum_prod_type]
  have h0 : ∀ s, s ≠ t → ∑ w, rhat Y ((λ_ U).inv ≫ (v ⊗ₘ g))
      (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) (s, w) * K.embR (s, w) k = 0 :=
    fun s hs => Finset.sum_eq_zero fun w _ => by
      rw [rhat_opened_pinDiag hf _ (s, w) (Ne.symm hs), zero_mul]
  rw [Fintype.sum_eq_single t h0]
  have h1 : ∀ w, rhat Y ((λ_ U).inv ≫ (v ⊗ₘ g))
      (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) (t, w) =
      pairReadAll Y v (t, a) (t, ()) * pairReadAll Y g (t, b) (t, cellKeptEquiv Y U w) := fun w => by
    have hr : rhat Y ((λ_ U).inv ≫ (v ⊗ₘ g))
        (t, (cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b))) (t, w) =
        pairReadAll Y ((λ_ U).inv ≫ (v ⊗ₘ g)) (t, cellKeptEquiv Y (X₁ ⊗ X₂)
          ((cellKeptEquiv Y (X₁ ⊗ X₂)).symm ((cellAppendEquiv Y X₁ X₂).symm (a, b)))) (t, cellKeptEquiv Y U w) := rfl
    rw [Equiv.apply_symm_apply] at hr
    exact hr.trans (unitFirst_atPin Y hv hg t hfix a b (cellKeptEquiv Y U w))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact (congrArg (· * K.embR (t,w) k) (h1 w)).trans (_root_.mul_assoc _ _ _)

end CellWordCode
end RNatCell
end SymPlGH.Evaluation.Odd.Record
