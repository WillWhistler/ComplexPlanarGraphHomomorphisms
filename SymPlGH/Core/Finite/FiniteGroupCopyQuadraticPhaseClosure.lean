module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticCoset

/-!
# Closure operations for finite-group quadratic phases

Pullback along a group homomorphism and pointwise multiplication
preserve the exact unit-modulus bicharacter condition. These are the
algebraic steps used when local group-copy marks are composed into a
global quadratic phase on a solution subgroup. No evaluation
algorithm or physical gadget is asserted here.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable {L : AddSubgroup A} {M : AddSubgroup B}

/-- Pulling a quadratic phase back along a homomorphism preserves its
normalization, modulus, and bicharacter polarization. -/
theorem GroupCopyQuadraticPhase.comp
    {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (f : M →+ L) :
    GroupCopyQuadraticPhase M (fun x => phase (f x)) := by
  constructor
  · simpa using hphase.at_zero
  · intro x
    exact hphase.norm_one (f x)
  · intro x y z
    simpa only [groupCopyPolarization, map_add] using
      hphase.polar_add_left (f x) (f y) (f z)
  · intro x y z
    simpa only [groupCopyPolarization, map_add] using
      hphase.polar_add_right (f x) (f y) (f z)

/-- Polarization distributes across pointwise products, including
the formal zero-denominator cases of complex division. -/
theorem groupCopyPolarization_mul
    (p q : L → ℂ) (x y : L) :
    groupCopyPolarization L (fun z => p z * q z) x y =
      groupCopyPolarization L p x y *
        groupCopyPolarization L q x y := by
  simp only [groupCopyPolarization, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Pointwise products of quadratic phases remain quadratic. -/
theorem GroupCopyQuadraticPhase.mul
    {p q : L → ℂ}
    (hp : GroupCopyQuadraticPhase L p)
    (hq : GroupCopyQuadraticPhase L q) :
    GroupCopyQuadraticPhase L (fun x => p x * q x) := by
  constructor
  · simp [hp.at_zero, hq.at_zero]
  · intro x
    rw [norm_mul, hp.norm_one, hq.norm_one, one_mul]
  · intro x y z
    rw [groupCopyPolarization_mul,
      groupCopyPolarization_mul,
      groupCopyPolarization_mul,
      hp.polar_add_left, hq.polar_add_left]
    ring
  · intro x y z
    rw [groupCopyPolarization_mul,
      groupCopyPolarization_mul,
      groupCopyPolarization_mul,
      hp.polar_add_right, hq.polar_add_right]
    ring

/-- The constant unit phase is quadratic. -/
theorem groupCopyQuadraticPhase_one :
    GroupCopyQuadraticPhase L (fun _ => (1 : ℂ)) := by
  constructor <;> simp [groupCopyPolarization]

end SymPlGH.Core
