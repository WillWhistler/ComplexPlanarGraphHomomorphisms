module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitTensorRead
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of a free input beside a unit on a word of two factors (Lemma 15.17)

Lemma 15.17 (the first position map: a vector of the centre on the first host letter beside
the unit of the second), Lemma 15.17 (the tensor rule of the reading at the pair).

For an actual map `g : U → X₁` and an actual unit `f₂ : 𝟙 → X₂`, the map `ρ⁻¹ (g ⊗ f₂) : U → X₁ X₂` read at the pin
`t`, at a free input `w` of `U`, is a sum over the pins of products: the block of the passage of the pins past `X₁`
applied to `g` read at `t`, times `f₂` read at the pin (`pairReadAll_freePair`). This is the free-input form of
`pairReadAll_unitPair`, whose first factor is a unit: the first input is left free, so that the reading keeps the
whole first position map of Lemma 15.17.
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


open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY


set_option maxHeartbeats 800000 in
/-- **A free input beside a unit, read at a pin, is a sum over the pins of products** (Lemma 15.17):
`ρ⁻¹ (g ⊗ f₂)` read at `t` at the input `w` is `Σ_x (B_(x t) g(t, ·, w))(a) f₂(x)(b)`. -/
theorem pairReadAll_freePair {U X₁ X₂ : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ X₁}
    {f₂ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ X₂}
    (hg : g.hom ∈ (EActY).actual) (hf₂ : f₂.hom ∈ (EActY).actual) (t : oneSlotPt S)
    (a : Fine.wordTy (YB) ((CBaseY) X₁)) (b : Fine.wordTy (YB) ((CBaseY) X₂)) (w : Fine.wordTy (YB) ((CBaseY) U)) :
    pairReadAll Y ((ρ_ U).inv ≫ (g ⊗ₘ f₂)) (t, (cellAppendEquiv Y X₁ X₂).symm (a, b)) (t, w) =
      ∑ x, (∑ a', passageBlock (cellPairPassMat Y X₁) x t a a' * pairReadAll Y g (t, a') (t, w)) *
        unitLegL Y f₂ x b := by
  have hT : (g ⊗ₘ f₂).hom ∈ (EActY).actual := actual_tensorHom_cell Y hg hf₂
  have hG : ((ρ_ U).inv ≫ (g ⊗ₘ f₂)).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ActualClass.rightUnitor_inv_mem _) hT
  have hc := pairReadAll_rightUnitor_hom_comp Y hG
  rw [Iso.hom_inv_id_assoc] at hc
  have h1 := congrFun (congrFun hc (t, (cellAppendEquiv Y X₁ X₂).symm (a, b)))
    (t, (cellAppendEquiv Y U (𝟙_ _)).symm (w, ()))
  rw [Matrix.mul_apply] at h1
  have h2 : ∑ c, pairReadAll Y ((ρ_ U).inv ≫ (g ⊗ₘ f₂)) (t, (cellAppendEquiv Y X₁ X₂).symm (a, b)) c *
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U)) ℂ).submatrix
        id (Prod.map id fun x => (cellAppendEquiv Y U (𝟙_ _) x).1) c
          (t, (cellAppendEquiv Y U (𝟙_ _)).symm (w, ())) =
      pairReadAll Y ((ρ_ U).inv ≫ (g ⊗ₘ f₂)) (t, (cellAppendEquiv Y X₁ X₂).symm (a, b)) (t, w) := by
    simp only [Matrix.submatrix_apply, id, Prod.map, Equiv.apply_symm_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (t, w)]
    · simp
    · intro c _ hc'
      simp [hc']
    · intro h; exact absurd (Finset.mem_univ _) h
  have ht := congrFun (congrFun (pairReadAll_tensorHom Y hg hf₂) (t, (a, b))) (t, (w, ()))
  have hb := congrFun (congrFun (pointBlock_tensorRule (cellPairPassMat_checkerboard Y X₁)
    (h := pairReadAll Y f₂) (fun x x' u w h => pairReadAll_pinDiag Y hf₂ h u w) (pairReadAll Y g) t) (a, b)) (w, ())
  rw [← h2, ← h1]
  refine ht.trans ?_
  exact hb.trans (tensorRule_block_apply _ _ _ t a b w ())

end RNatCell

end SymPlGH.Evaluation.Odd.Record
