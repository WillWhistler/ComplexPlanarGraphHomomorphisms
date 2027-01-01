module

public import SymPlGH.Core.Boolean.BooleanModFourPivotSums
public import SymPlGH.Core.Boolean.BooleanPhaseSum

/-!
# Exact sum on an orthogonal Boolean basis

When the full polar form vanishes between distinct supplied basis
vectors, the mod-four phase has no mixed terms in those coordinates.
Its entire Boolean sum is the product of unary blocks. This includes
the terminal zero-polar branch of full-polar elimination.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)
open scoped Classical BigOperators

variable {V : Type*} [AddCommGroup V]
variable [Module (ZMod 2) V]
variable {C : BilinForm (ZMod 2) V}
variable {K : Type*} [CommRing K]

/-- A mod-four quadratic phase is additive across pairwise
orthogonal finite vectors. -/
theorem BooleanModFourQuadratic.map_sum_of_pairwise_orthogonal
    {I : Type*} [Fintype I]
    (Q : BooleanModFourQuadratic C)
    (f : I → V)
    (horth : ∀ i j, i ≠ j → C (f i) (f j) = 0) :
    Q (∑ i, f i) = ∑ i, Q (f i) := by
  classical
  have hs (s : Finset I) :
      Q (∑ i ∈ s, f i) = ∑ i ∈ s, Q (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [Q.map_zero]
    | @insert i s hi ih =>
      have hcross :
          C (f i) (∑ j ∈ s, f j) = 0 := by
        calc
          C (f i) (∑ j ∈ s, f j) =
              ∑ j ∈ s, C (f i) (f j) := by simp
          _ = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            exact horth i j
              (by rintro rfl; exact hi hj)
      calc
        Q (∑ j ∈ insert i s, f j) =
            Q (f i + ∑ j ∈ s, f j) := by
          rw [Finset.sum_insert hi]
        _ = Q (f i) + Q (∑ j ∈ s, f j) +
              evenLift (C (f i) (∑ j ∈ s, f j)) :=
          Q.polar _ _
        _ = Q (f i) + ∑ j ∈ s, Q (f j) := by
          rw [ih, hcross]
          simp
        _ = ∑ j ∈ insert i s, Q (f j) := by
          rw [Finset.sum_insert hi]
  simpa using hs Finset.univ

/-- The fourth-root character maps a finite mod-four sum to the
corresponding product. -/
theorem fourthPhase_sum
    {I : Type*} [Fintype I]
    (ι : K) (hι : ι ^ 2 = -1)
    (f : I → ZMod 4) :
    fourthPhase ι (∑ i, f i) =
      ∏ i, fourthPhase ι (f i) := by
  classical
  have hs (s : Finset I) :
      fourthPhase ι (∑ i ∈ s, f i) =
        ∏ i ∈ s, fourthPhase ι (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,
        Finset.prod_insert hi,
        fourthPhase_add ι hι, ih]
  simpa using hs Finset.univ

/-- The exact terminal product for a supplied pairwise-orthogonal
family of Boolean coordinate vectors. -/
theorem BooleanModFourQuadratic.orthogonal_boolean_sum
    {I : Type*} [Fintype I]
    (Q : BooleanModFourQuadratic C)
    (ι : K) (hι : ι ^ 2 = -1)
    (basis : I → V)
    (horth : ∀ i j, i ≠ j →
      C (basis i) (basis j) = 0) :
    (∑ bits : I → Bool,
      fourthPhase ι
        (Q (∑ i, boolToF2 (bits i) • basis i))) =
      ∏ i, (1 + fourthPhase ι (Q (basis i))) := by
  have hpoint (bits : I → Bool) :
      fourthPhase ι
        (Q (∑ i, boolToF2 (bits i) • basis i)) =
      ∏ i,
        if bits i then fourthPhase ι (Q (basis i))
          else 1 := by
    rw [Q.map_sum_of_pairwise_orthogonal]
    · rw [fourthPhase_sum ι hι]
      apply Finset.prod_congr rfl
      intro i _
      rw [Q.map_smul,
        fourthPhase_z4OfF2_mul]
      cases bits i <;> simp [boolToF2]
    · intro i j hij
      simp [horth i j hij]
  simp_rw [hpoint]
  exact boolean_product_sum
    (fun i => fourthPhase ι (Q (basis i)))

end SymPlGH.Core
