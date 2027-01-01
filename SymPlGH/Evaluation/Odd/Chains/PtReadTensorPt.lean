module

public import SymPlGH.Evaluation.Odd.Chains.PtReadLegMul

/-!
# The tensor rule read at a point (Lemmas 15.17 and 13.25)

Lemma 15.17 (the reading at the pair of slots), Lemma 13.25 (the tensor rules),
Lemma 15.17 (the product: the second legs multiply at the pins reached past the first).

For `m₁ : Z₁ → Y₁` and `m₂ : Z₂ → Y₂`, the map `m₁ ⊗ m₂ = (m₁ ▷ Z₂) (Y₁ ◁ m₂)` read at the point `t`
(`rd_tensor_pt`) is `m₁` read at `t` followed by `m₂` read at the points `s` reached past the output of `m₁`, weighted by
the cut of the passage `Q^s_t = passCut Y₁ s t` on the output coordinates of `m₁`:
`Σ_(y₁', s) m₂_s(y₂ | z₂) Q^s_t(y₁, y₁') m₁_t(y₁' | z₁)`. When `m₂` reads as zero at every point but `t₀`
(`rd_tensor_pt_of_cut`) only `s = t₀` remains: the second factor of the product is read at the pin reached past
the first output, which collapses to `t₀` exactly when that passage is literal on the coordinates in question.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

namespace PtRead

/-- **The tensor rule read at a point**: `m₁ ⊗ m₂` at `t` is `m₁` at `t`, then `m₂` at the points `s` reached past
the output of `m₁`, weighted by the cut `Q^s_t` of the passage on the output coordinates of `m₁`. -/
theorem rd_tensor_pt {Z₁ Y₁ Z₂ Y₂ : C} (hY₁ : K.wire Y₁) (hZ₂ : K.wire Z₂) {m₁ : Z₁ ⟶ Y₁} {m₂ : Z₂ ⟶ Y₂}
    (h₁ : K.act m₁) (h₂ : K.act m₂) (t : K.Pt) (y₁ : K.ι Y₁) (y₂ : K.ι Y₂) (z₁ : K.ι Z₁) (z₂ : K.ι Z₂) :
    K.rd ((m₁ ▷ Z₂) ≫ (Y₁ ◁ m₂)) (t, K.pt Y₁ Y₂ y₁ y₂) (t, K.pt Z₁ Z₂ z₁ z₂) =
      ∑ y₁', ∑ s, K.rd m₂ (s, y₂) (s, z₂) * K.passCut Y₁ s t y₁ y₁' * K.rd m₁ (t, y₁') (t, z₁) := by
  have a1 := K.act_whiskerRight hZ₂ h₁
  have a2 := K.act_whiskerLeft hY₁ h₂
  rw [K.rd_comp a1 a2, K.rd_mul_apply_pt a2, K.sum_tens]
  refine Finset.sum_congr rfl fun y₁' _ => ?_
  rw [Finset.sum_eq_single z₂ (fun z₂' _ hz => by rw [K.rd_whiskerRight hZ₂ h₁]; simp [hz]) (by simp)]
  rw [K.rd_whiskerRight hZ₂ h₁, K.rd_whiskerLeft hY₁ h₂]
  simp only [K.tens_pt, ite_true, mul_one, passCut, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single s (fun s' _ hs => by rw [K.rd_diag h₂ _ _ (Ne.symm hs)]; ring) (by simp)]
  ring

end PtRead

end SymPlGH.Evaluation.Odd.Chains
