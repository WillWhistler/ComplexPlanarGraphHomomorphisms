module

public import SymPlGH.Problem.Planar.PlanarCountingExactFieldRoots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Field

/-!
# Constant Gram phases from a fixed field

The square of the normalized phase is the ratio between a nonzero
complex number and its conjugate. A dense family of torsion phases
whose squares lie in one number field therefore forces one phase
on the whole connected neighbourhood.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement Set

private theorem normalizedPhase_sq (z : ℂ) (live : z ≠ 0) :
    (z / (‖z‖ : ℂ)) ^ 2 = z / star z := by
  rw [div_pow, ← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj,
    Complex.star_def, pow_two]
  rw [mul_div_mul_left _ _ live]

/-- The fixed field phase is constant on preconnected sets. -/
theorem fixedFieldPhase_eq_on_preconnected {X : Type*} [TopologicalSpace X]
    {U D : Set X} (openU : IsOpen U) (connected : IsPreconnected U) (dense : Dense D)
    (F : ExactFieldPresentation) (embed : F.K →+* ℂ) (f : X → ℂ)
    (continuous : ContinuousOn f U) (live : ∀ x ∈ U, f x ≠ 0)
    (squareField : ∀ x ∈ U ∩ D, ∃ a : F.K, embed a = f x / star (f x))
    (torsion : ∀ x ∈ U ∩ D, ∃ n : ℕ, 0 < n ∧ (f x / (‖f x‖ : ℂ)) ^ n = 1)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    f x / (‖f x‖ : ℂ) = f y / (‖f y‖ : ℂ) := by
  let phase (x : X) := f x / (‖f x‖ : ℂ)
  let squares (x : X) := (phase x) ^ 2
  let menu : Set ℂ := embed '' {a : F.K | ∃ n : ℕ, 0 < n ∧ a^n = 1}
  have finite : menu.Finite := F.finite_complex_root_images embed
  have phaseContinuous : ContinuousOn phase U :=
    continuous.div (Complex.continuous_ofReal.continuousOn.comp continuous.norm
      (fun _ _ => Set.mem_univ _)) (fun x hx =>
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (live x hx)))
  have squareContinuous : ContinuousOn squares U := phaseContinuous.pow 2
  have onDense : MapsTo squares (U ∩ D) menu := by
    intro x hx
    obtain ⟨a, read⟩ := squareField x hx
    obtain ⟨n, positive, root⟩ := torsion x hx
    have hs : squares x = embed a :=
      (normalizedPhase_sq (f x) (live x hx.1)).trans read.symm
    refine ⟨a, ⟨n, positive, embed.injective ?_⟩, hs.symm⟩
    rw [map_pow, map_one, ← hs]
    change ((phase x) ^ 2) ^ n = 1
    rw [pow_right_comm, show phase x ^ n = 1 from root, one_pow]
  have onU : MapsTo squares U menu := by
    intro x hx
    have cf : ContinuousWithinAt squares (U ∩ D) x :=
      (squareContinuous x hx).mono inter_subset_left
    have hcl := cf.mem_closure (dense.open_subset_closure_inter openU hx) onDense
    simpa only [finite.isClosed.closure_eq] using hcl
  have squareConstant : ∀ z ∈ U, phase z ^ 2 = phase x ^ 2 :=
    fun z hz => connected.constant_of_mapsTo finite.isDiscrete squareContinuous onU hz hx
  have inPair : MapsTo phase U ({phase x, -phase x} : Set ℂ) := by
    intro z hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (squareConstant z hz) with same | negated
    · exact Set.mem_insert_iff.mpr (Or.inl same)
    · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr negated))
  exact connected.constant_of_mapsTo (Set.toFinite _).isDiscrete phaseContinuous inPair hx hy

end SymPlGH.TwoSorted
