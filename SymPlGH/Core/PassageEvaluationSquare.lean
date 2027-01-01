module

public import SymPlGH.Core.MixedProbeCableUnitary
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# The evaluation square of a passage and its cable

Section 14: for a passage `h : U ⊗ X → X ⊗ U`
natural for the COPY of `U` (its blocks a magic array) and its cable `c` through the matrix host
`End(X)` (the mixed cable `Z ↦ ∑ₖ h_{ka} Z h_{kb}`), the evaluation `ev : End(X) ⊗ X → X` satisfies
`h (I ⊗ ev) = (ev ⊗ I)(I ⊗ h)(c ⊗ I)`. If the cable preserves the range of an embedding
`θ : Y → End(X)`, `c (I ⊗ θ) = (θ ⊗ I) r`, the curried action `m(e_j ⊗ v) = θ(j) v` satisfies the
square `h (I ⊗ m) = (m ⊗ I)(I ⊗ h)(r ⊗ I)` on `U ⊗ Y ⊗ X`; in blocks
`h_{ka} θ(j) = ∑_{j', b} r_{(j', b), (a, j)} θ(j') h_{kb}`.

* `passage_evaluation_square`, `passage_action_square`.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open scoped Matrix Kronecker

variable {X U Y : Type} [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U] [Fintype Y] [DecidableEq Y]

/-- **The evaluation square**: in entries, `h_{ka}(x, x₁) [x₂ = y]` equals the evaluation of
the cable followed by the passage. -/
theorem passage_evaluation_square {h : Matrix (X × U) (U × X) ℂ} (blocks : CheckerboardBlockProjections h)
    (k a : U) (x x₁ x₂ y : X) :
    passageBlock h k a x x₁ * (if x₂ = y then 1 else 0) =
      ∑ b, ∑ v, mixedProbePassage h h ((x, v), b) (a, (x₁, x₂)) * passageBlock h k b v y := by
  simp only [mixedProbePassage_apply]
  have inner : ∀ k' : U, ∑ b, ∑ v, passageBlock h k' b x₂ v * passageBlock h k b v y =
      if k' = k then (if x₂ = y then 1 else 0) else 0 := by
    intro k'
    have col (b : U) : ∑ v, passageBlock h k' b x₂ v * passageBlock h k b v y =
        (passageBlock h k' b * passageBlock h k b) x₂ y := by rw [Matrix.mul_apply]
    simp only [col, blocks.columnProduct]
    by_cases e : k' = k
    · subst e
      simp only [ite_true]
      rw [← Matrix.sum_apply, blocks.rowSum, Matrix.one_apply]
    · simp [e]
  calc passageBlock h k a x x₁ * (if x₂ = y then 1 else 0)
      = ∑ k', passageBlock h k' a x x₁ * (if k' = k then (if x₂ = y then 1 else 0) else 0) := by
        simp [mul_ite]
    _ = ∑ k', passageBlock h k' a x x₁ * ∑ b, ∑ v, passageBlock h k' b x₂ v * passageBlock h k b v y := by
        simp only [inner]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k' _ => by ring

/-- The operator `θ(j)` on `X` read from an embedding `θ : Y → End(X)` in matrix-entry coordinates. -/
def embeddedOperator (θ : Matrix (X × X) Y ℂ) (j : Y) : Matrix X X ℂ := Matrix.of fun x y => θ (x, y) j

/-- **The action square** (Section 13): if the cable of `h` through `End(X)` preserves the range
of `θ`, with restriction `r`, then `h_{ka} θ(j) = ∑_{j', b} r_{(j', b), (a, j)} θ(j') h_{kb}`. -/
theorem passage_action_square {h : Matrix (X × U) (U × X) ℂ} (blocks : CheckerboardBlockProjections h)
    (θ : Matrix (X × X) Y ℂ) (r : Matrix (Y × U) (U × Y) ℂ)
    (restrict : mixedProbePassage h h * ((1 : Matrix U U ℂ) ⊗ₖ θ) = (θ ⊗ₖ (1 : Matrix U U ℂ)) * r)
    (k a : U) (j : Y) :
    passageBlock h k a * embeddedOperator θ j =
      ∑ j', ∑ b, r (j', b) (a, j) • (embeddedOperator θ j' * passageBlock h k b) := by
  ext x y
  have entryR (x' v : X) (b : U) : ∑ q : X × X, mixedProbePassage h h ((x', v), b) (a, q) * θ q j =
      ∑ j', θ (x', v) j' * r (j', b) (a, j) := by
    have e := congrFun (congrFun restrict ((x', v), b)) (a, j)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at e
    simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Fintype.sum_prod_type] using e
  calc (passageBlock h k a * embeddedOperator θ j) x y
      = ∑ x₁, ∑ x₂, passageBlock h k a x x₁ * (if x₂ = y then 1 else 0) * θ (x₁, x₂) j := by
        simp only [Matrix.mul_apply, embeddedOperator, Matrix.of_apply]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        simp
    _ = ∑ x₁, ∑ x₂, (∑ b, ∑ v, mixedProbePassage h h ((x, v), b) (a, (x₁, x₂)) * passageBlock h k b v y) *
          θ (x₁, x₂) j := by
        simp only [passage_evaluation_square blocks]
    _ = ∑ b, ∑ v, ∑ x₁, ∑ x₂, mixedProbePassage h h ((x, v), b) (a, (x₁, x₂)) * θ (x₁, x₂) j *
          passageBlock h k b v y := by
        simp only [Finset.sum_mul]
        calc _ = ∑ x₁, ∑ b, ∑ v, ∑ x₂, mixedProbePassage h h ((x, v), b) (a, (x₁, x₂)) *
              passageBlock h k b v y * θ (x₁, x₂) j := by
              refine Finset.sum_congr rfl fun x₁ _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x₁ _ =>
                Finset.sum_congr rfl fun x₂ _ => by ring
    _ = ∑ b, ∑ v, (∑ q : X × X, mixedProbePassage h h ((x, v), b) (a, q) * θ q j) * passageBlock h k b v y := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul]
    _ = ∑ b, ∑ v, ∑ j', θ (x, v) j' * r (j', b) (a, j) * passageBlock h k b v y := by
        simp only [entryR, Finset.sum_mul]
    _ = _ := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, embeddedOperator,
          Matrix.of_apply, Finset.mul_sum]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun (b : U) _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun (v : X) _ => Finset.sum_congr rfl fun (j' : Y) _ => by ring

end SymPlGH.CopyPartition
