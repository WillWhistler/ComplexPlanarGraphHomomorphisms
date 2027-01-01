module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPhaseClosure

/-!
# Quadratic phases through a surjective additive map

A normalized quadratic phase constant on the fibers of a surjective
additive homomorphism descends to an exact normalized quadratic phase
on the target. This algebraic result does not select a physical gadget
or evaluate a Gauss sum.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable {L : AddSubgroup A} {M : AddSubgroup B}

/-- A quadratic phase descends through a surjective additive map when
it is constant on every fiber. The descended table reproduces every
source value exactly. -/
theorem GroupCopyQuadraticPhase.exists_descend_of_fiber_constant
    {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (f : L →+ M) (hsurj : Function.Surjective f)
    (hconstant : ∀ x y : L,
      f x = f y → phase x = phase y) :
    ∃ targetPhase : M → ℂ,
      GroupCopyQuadraticPhase M targetPhase ∧
        ∀ x : L, targetPhase (f x) = phase x := by
  classical
  let preimage : M → L := fun y => Classical.choose (hsurj y)
  have hpreimage (y : M) : f (preimage y) = y :=
    Classical.choose_spec (hsurj y)
  let targetPhase : M → ℂ := fun y => phase (preimage y)
  have hdesc (x : L) : targetPhase (f x) = phase x :=
    hconstant (preimage (f x)) x (hpreimage (f x))
  have hpolar (x y : L) :
      groupCopyPolarization M targetPhase (f x) (f y) =
        groupCopyPolarization L phase x y := by
    simp only [groupCopyPolarization, ← map_add, hdesc]
  refine ⟨targetPhase, ?_, hdesc⟩
  constructor
  · simpa only [map_zero] using
      (hdesc (0 : L)).trans hphase.at_zero
  · intro y
    obtain ⟨x, rfl⟩ := hsurj y
    simpa only [hdesc] using hphase.norm_one x
  · intro a b c
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    obtain ⟨z, rfl⟩ := hsurj c
    simpa only [← map_add, hpolar] using
      hphase.polar_add_left x y z
  · intro a b c
    obtain ⟨x, rfl⟩ := hsurj a
    obtain ⟨y, rfl⟩ := hsurj b
    obtain ⟨z, rfl⟩ := hsurj c
    simpa only [← map_add, hpolar] using
      hphase.polar_add_right x y z

end SymPlGH.Core
