module

public import SymPlGH.Evaluation.Odd.Typed.Cyclic
public import SymPlGH.Evaluation.Frames.Numerical

/-!
# The positivity and commutation rules for typed actual diagrams at a cyclic presentation

Lemma 13.1 and Corollary 13.2 (an actual nonzero positive operator is a positive multiple of a
projection, and actual orthogonal projections fixing one common nonzero vector commute); Lemma 15.6 (the actual
class and its whole finite type).

At a framed cyclic presentation with finite raw type, every typed diagram of its local palette
has finite power rays (`Typed.typedFinitePowerRays`), so:

* `typed_R1`: a positive typed endomorphism is zero or a positive multiple of a projection;
* `typed_projection_of_fixed`: a positive typed endomorphism fixing a nonzero vector is a
  projection;
* `finitePowerRays_smul`, `typedFinitePowerRays_of_eq_smul`: a nonzero multiple of a typed
  diagram (the scale of a placed operator) has finite power rays;
* `compression_finitePowerRays`, `supported_finitePowerRays`: a supported actual map (Lemma 15.6), the compression
  `ι^* F ι` to the range of a typed projection `P = ι ι^*`, has finite power rays;
* `typed_R2`: two typed projections with a common fixed nonzero vector commute (the composite
  `p q p` is again a typed diagram).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Typed
open scoped Matrix ComplexOrder

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

/-- Finite power rays are kept by a scalar multiple. -/
theorem finitePowerRays_smul {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (c : ℂ)
    (finite : FinitePowerRays M) : FinitePowerRays (c • M) := by
  by_cases hc : c = 0
  · subst hc
    apply (Set.finite_singleton (projectiveRay ℂ (0 : Matrix n n ℂ))).subset
    rintro _ ⟨j, rfl⟩
    simp [zero_smul, zero_pow (Nat.succ_ne_zero j)]
  · apply finite.subset
    rintro _ ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    simp only [smul_pow]
    simp only [projectiveRay]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (pow_ne_zero _ hc)) _).symm

end SymPlGH.Evaluation.Odd
