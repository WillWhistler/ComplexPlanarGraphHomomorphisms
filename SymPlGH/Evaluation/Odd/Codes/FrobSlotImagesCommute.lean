module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedReaders

/-!
# Slot images of two codes commute when the crossing exchanges the two vectors (Lemma 13.19 and Section 15)

Lemma 13.19 and Section 15 (positions act equally on both sides of a transported lift; the copied
point flips through the new codes).

For a resolution of the regular frame, the readers `∑_h a_h z_(h,x)` and `∑_(h') b_(h') z_(h',y)` of a vector `a` of a
code `s` at a place `x` and a vector `b` of a code `t` at a place `y` commute when the crossing of `s` through `t`
carries `a ⊗ b` to `b ⊗ a` (`FrameResolution.vecReader_commute_of_cross`): the slot readers exchange through the
crossing (`sum_cross_smul_z`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

namespace FrobCodeFamily.Coords.FrameResolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}

/-- **Slot readers of two vectors commute when the crossing exchanges them** (Lemma 13.19). -/
theorem vecReader_commute_of_cross (R : C.FrameResolution k) {s t : σ} (a : (F.code s).H → ℂ)
    (b : (F.code t).H → ℂ)
    (hT : ∀ g : (F.code t).H × (F.code s).H, ∑ h, ∑ h', F.T s t g (h, h') * (a h * b h') = b g.1 * a g.2)
    (x : C.X s) (y : C.X t) :
    (∑ h', b h' • R.z t h' y) * (∑ h, a h • R.z s h x) = (∑ h, a h • R.z s h x) * (∑ h', b h' • R.z t h' y) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  calc ∑ h', ∑ h, (a h * b h') • (R.z t h' y * R.z s h x)
      = ∑ h', ∑ h, ∑ g : (F.code t).H × (F.code s).H,
          (F.T s t g (h, h') * (a h * b h')) • (R.z s g.2 x * R.z t g.1 y) := by
        refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => ?_
        rw [← R.sum_cross_smul_z s t h h' x y, Finset.smul_sum]
        exact Finset.sum_congr rfl fun g _ => by rw [smul_smul, mul_comm]
    _ = ∑ g : (F.code t).H × (F.code s).H, (b g.1 * a g.2) • (R.z s g.2 x * R.z t g.1 y) := by
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun h _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← hT g, Finset.sum_smul]
        exact Finset.sum_congr rfl fun h _ => by rw [Finset.sum_smul]
    _ = ∑ h, ∑ h', (b h' * a h) • (R.z s h x * R.z t h' y) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]

end FrobCodeFamily.Coords.FrameResolution

end SymPlGH.Evaluation.Odd.Codes
