module

public import SymPlGH.Evaluation.Odd.Codes.FrobCopyPoints
public import SymPlGH.Evaluation.Odd.Codes.FrobSlotImagesCommute

/-!
# The right multiplications by the images of the points at a place (Lemmas 13.19 and 15.17)

Lemma 13.19 (opened points; the merges turn every code crossing into exchange of copies),
Section 15.

For a resolution of the regular frame:

* `FrameResolution.rightMulM_copyImage_mul_same`: at one place of a COPY code the right multiplications by the images
  of the points are orthogonal idempotents;
* `FrameResolution.rightMulM_copyImage_comm_of_literal`: the right multiplications by the images of points of two codes
  at any two places commute when the crossing of the two codes is literal.

These are the two families of the pins of a position (`Fine.pin_mul_placeFactor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open SymPlGH.Evaluation.Odd.Structure (rightMulM)

namespace FrobCodeFamily.Coords.FrameResolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- **At one place of a COPY code the right multiplications by the images of the points are orthogonal
idempotents.** -/
theorem rightMulM_copyImage_mul_same {s : σ} (hs : (F.code s).IsCopy) (i : Fin (Fintype.card (C.X s)))
    (h h' : (F.code s).H) :
    rightMulM R.toSlotFrame.mul (R.copyImage s i h) * rightMulM R.toSlotFrame.mul (R.copyImage s i h') =
      if h = h' then rightMulM R.toSlotFrame.mul (R.copyImage s i h) else 0 := by
  rw [R.rightMulM_copyImage, R.rightMulM_copyImage, R.z_mul_z_copy hs h' h]
  by_cases hh : h = h'
  · subst hh; simp
  · rw [ite_eq_right (fun e => hh e.symm), ite_eq_right hh]

/-- **The right multiplications by the images of the points of two codes commute** when the crossing of the two
codes is literal: `T_(s,t) (h, h') = e_(h', h)`. -/
theorem rightMulM_copyImage_comm_of_literal {s t : σ}
    (hlit : ∀ (g : (F.code t).H × (F.code s).H) (h : (F.code s).H) (h' : (F.code t).H),
      F.T s t g (h, h') = if g = (h', h) then 1 else 0)
    (i : Fin (Fintype.card (C.X s))) (j : Fin (Fintype.card (C.X t))) (h : (F.code s).H) (h' : (F.code t).H) :
    rightMulM R.toSlotFrame.mul (R.copyImage s i h) * rightMulM R.toSlotFrame.mul (R.copyImage t j h') =
      rightMulM R.toSlotFrame.mul (R.copyImage t j h') * rightMulM R.toSlotFrame.mul (R.copyImage s i h) := by
  rw [R.rightMulM_copyImage, R.rightMulM_copyImage]
  have key := R.vecReader_commute_of_cross (fun g => if g = h then (1 : ℂ) else 0)
    (fun g => if g = h' then (1 : ℂ) else 0) (fun g => by
      simp only [hlit, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single h (fun b _ hb => by simp [hb]) (by simp)]
      rw [Finset.sum_eq_single h' (fun b _ hb => by simp [hb]) (by simp)]
      obtain ⟨g1, g2⟩ := g
      by_cases e1 : g1 = h' <;> by_cases e2 : g2 = h <;> simp [e1, e2])
    ((Fintype.equivFin (C.X s)).symm i) ((Fintype.equivFin (C.X t)).symm j)
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at key
  exact key.symm

end FrobCodeFamily.Coords.FrameResolution

end SymPlGH.Evaluation.Odd.Codes
