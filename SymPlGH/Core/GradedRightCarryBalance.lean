module

public import SymPlGH.Core.GradedRightCarryChart
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# Natural actions preserve the balanced carry cut

The right action on the coarse range and the left action on the
fine range have the same neutral coarse passage. Close their
inserted neutral ports with its transparent COPY cup.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {I J C : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype C] [DecidableEq C]

/-- The unscaled diagonal coefficient of the coarse class action. -/
abbrev carryCoarseDelta {C : Type*} [DecidableEq C] (a b : C) : ℂ :=
  if a = b then 1 else 0

local notation "δ" => carryCoarseDelta

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem coarse_pairing (c d : C) : (∑ h, δ c h * δ d h) = δ c d := by
  rw [Finset.sum_eq_single c]
  · by_cases same : c = d
    · simp [carryCoarseDelta, same]
    · simp [carryCoarseDelta, same, Ne.symm same]
  · intro h _ off
    simp [carryCoarseDelta, Ne.symm off]
  · simp

/-- Naturality of the right action on the coarse range, naturality
of the left action on the fine range, and the common coarse cup
imply the balanced support square. The fine action has its
normalizing class width divided out. -/
theorem successiveRightCarry_support_of_coarseActions
    (parent : J → C) (phase : J → ℂ) (unit : ∀ j, star (phase j) * phase j = 1)
    (L : Matrix (C × I) (I × C) ℂ) (M : Matrix (J × I) (I × J) ℂ)
    (G : Matrix (C × I) (I × C) ℂ)
    (rightAction : ∀ (z y : I) (co ci h : C),
      passageBlock L z y co ci * δ ci h =
        ∑ k, passageBlock L k y co ci * passageBlock G z k co h)
    (leftAction : ∀ (z y : I) (jo ji : J) (h : C),
      passageBlock M z y jo ji * δ (parent ji) h =
        ∑ k, passageBlock G k y (parent jo) h * passageBlock M z k jo ji)
    (cup : ∀ (z y : I) (c d : C),
      (∑ a : I, ∑ h : C, passageBlock G a y c h * passageBlock G z a d h) =
        if z = y then δ c d else 0) :
    let F := rightCarryFusion parent phase
    let B := Fᴴ * F
    let S := successiveCarrierPassage L M
    S * ((1 : Matrix I I ℂ) ⊗ₖ B) = (B ⊗ₖ (1 : Matrix I I ℂ)) * S := by
  dsimp only
  rw [rightCarryFusion_initialProjection parent phase unit, matrixCarrierNaturality_iff_block]
  intro z y
  ext ⟨co,jo⟩ ⟨ci,ji⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, passageBlock_successiveCarrierPassage, Matrix.sum_apply]
  simp only [Matrix.kronecker_apply]
  let A (a : I) := passageBlock L a y co ci
  let B (a : I) := passageBlock M z a jo ji
  let F (a k : I) (h : C) := passageBlock G a k co h
  let H (k a : I) (h : C) := passageBlock G k a (parent jo) h
  let term (a : I) (h : C) (k m : I) := (A k * B m) * (F a k h * H m a h)
  change (∑ a, A a * B a) * δ ci (parent ji) = δ co (parent jo) * (∑ a, A a * B a)
  calc
    _ = ∑ a, ∑ h, (A a * δ ci h) * (B a * δ (parent ji) h) := by
      rw [← coarse_pairing ci (parent ji), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _ = ∑ a, ∑ h, ∑ k, ∑ m, term a h k m := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro h _
      dsimp only [A, B]
      rw [rightAction, leftAction, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      dsimp only [term, A, B, F, H]
      ring
    _ = ∑ k, ∑ m, ∑ a, ∑ h, term a h k m := by
      calc
        _ = ∑ a, ∑ k, ∑ h, ∑ m, term a h k m := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
        _ = ∑ k, ∑ a, ∑ h, ∑ m, term a h k m := Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro k _
          calc
            _ = ∑ a, ∑ m, ∑ h, term a h k m := by
              apply Finset.sum_congr rfl
              intro a _
              exact Finset.sum_comm
            _ = _ := Finset.sum_comm
    _ = ∑ k, ∑ m, (A k * B m) * (if m = k then δ co (parent jo) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro m _
      simpa only [term, ← Finset.mul_sum, F, H] using
        congrArg (fun v : ℂ => (A k * B m) * v) (cup m k co (parent jo))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single k]
      · simp only [ite_true]
        exact mul_comm _ _
      · intro m _ off
        simp [off]
      · simp

end SymPlGH.CopyPartition
