module

public import SymPlGH.Decision.Mixed.Replica

/-!
# Torsion ratios from the mixed tests

Theorem 41.3 (the functionals `L_{x,y}` are checked on a basis of each space; all tests vanish on the replica
of a diagram exactly when its original table is flat; external scalars outside `K` are removed before taking images,
and any required normalization is applied afterwards) and Theorem 43.4 (the result pulls back to the physical table up
to a common scalar).

Soundness of the mixed test needs the field hypothesis: the tested table has values in `ℚ(ζ_N)` up to one complex
scale, the original representative.

* `hasTorsionRatios_of_mixedSpan`: if every vector of `T` passes the head and tail tests at coordinates read by a
  linear map, and a member of the span of `T` reads a nonzero multiple of the mixed replica of a field table `f`, then
  `f` has torsion ratios.
* `hasTorsionRatios_of_mixedSpan_scaled`: the same for a complex table that is a nonzero multiple of the reading of
  `f`; the physical table then follows by `hasTorsionRatios_of_pullback`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Replica

open SymPlGH.Decision.Arithmetic SymPlGH

variable {N : ℕ} {X V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **A scaled mixed replica in a tested span has torsion ratios** (Theorem 41.3). -/
theorem hasTorsionRatios_of_mixedSpan {p : ℕ} {lam : Fin (p + 1) → ℕ} (hlam : DetectsTorsion N lam)
    (rd : V →ₗ[ℂ] ((Fin (p + 1) → X) → ℂ)) {T : Set V}
    (hT : ∀ v ∈ T, ∀ x y, rd v (replicaHead p x y) = rd v (replicaTail p x y)) {F : V}
    (hF : F ∈ Submodule.span ℂ T) (f : X → cycField N) {c : ℂ} (hc : c ≠ 0)
    (hread : rd F = c • mixedReplica N lam f) : HasTorsionRatios f := by
  refine hasTorsionRatios_of_mixedReplica hlam fun x y => ?_
  have h := headTail_of_span p rd hT hF x y
  rw [hread, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h
  exact mul_left_cancel₀ hc h

/-- **The complex table of an original representative passing the tests has torsion ratios**: a complex table `τ`
that is a nonzero multiple of the reading of a field table `f` whose scaled mixed replica lies in the tested
span. -/
theorem hasTorsionRatios_of_mixedSpan_scaled {p : ℕ} {lam : Fin (p + 1) → ℕ} (hlam : DetectsTorsion N lam)
    (rd : V →ₗ[ℂ] ((Fin (p + 1) → X) → ℂ)) {T : Set V}
    (hT : ∀ v ∈ T, ∀ x y, rd v (replicaHead p x y) = rd v (replicaTail p x y)) {F : V}
    (hF : F ∈ Submodule.span ℂ T) (f : X → cycField N) {c : ℂ} (hc : c ≠ 0)
    (hread : rd F = c • mixedReplica N lam f) {τ : X → ℂ} {κ : ℂ} (hκ : κ ≠ 0)
    (hτ : ∀ x, τ x = κ * (f x : ℂ)) : HasTorsionRatios τ :=
  hasTorsionRatios_of_fieldRep hκ hτ (hasTorsionRatios_of_mixedSpan hlam rd hT hF f hc hread)

end SymPlGH.Decision.Replica
