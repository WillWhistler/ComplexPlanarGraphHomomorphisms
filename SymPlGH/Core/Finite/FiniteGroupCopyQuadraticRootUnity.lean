module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticDerivativeBridge
public import SymPlGH.Core.Finite.FiniteGroupQuadraticRootUnity

/-!
# Root-of-unity bounds for group-copy terminal phases

Each unit-modulus quadratic phase on one support subgroup has values
of order dividing twice any annihilator of that subgroup. For a fixed
finite palette mark its cardinality supplies such an annihilator. A
uniform annihilator, when available for varying assignment groups,
gives a fixed cyclotomic bound even as the instance size grows.
-/

@[expose] public section

namespace SymPlGH.Core

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {phase : L → ℂ}

/-- One normalized group-copy phase value has order dividing `2n`
whenever its argument alone is annihilated by `n`. -/
theorem GroupCopyQuadraticPhase.pow_two_of_nsmul_eq_zero
    (hphase : GroupCopyQuadraticPhase L phase)
    (n : ℕ) (x : L) (hx : n • x = 0) :
    phase x ^ (2 * n) = 1 := by
  let u := hphase.toUnits
  have hzero : u 0 = 1 := by
    apply Units.val_injective
    simpa [u] using hphase.at_zero
  have hbits :=
    (groupSecondDerivative_constant_iff_bicharacter u).mp
      hphase.secondDerivative_constant
  have hpow := groupQuadraticPhase_pow_two_of_nsmul_eq_zero
    u hzero n x hx hbits.1 hbits.2
  apply_fun Units.val at hpow
  simpa [u] using hpow

/-- Every value of a group-copy quadratic phase has order dividing
twice any supplied additive annihilator of its support group. -/
theorem GroupCopyQuadraticPhase.pow_two_annihilator
    (hphase : GroupCopyQuadraticPhase L phase)
    (n : ℕ) (hkill : ∀ x : L, n • x = 0)
    (x : L) :
    phase x ^ (2 * n) = 1 :=
  hphase.pow_two_of_nsmul_eq_zero n x (hkill x)

/-- Cardinality supplies an annihilator for every finite support
subgroup, including groups of even exponent. -/
theorem GroupCopyQuadraticPhase.pow_two_card
    [Fintype L]
    (hphase : GroupCopyQuadraticPhase L phase)
    (x : L) :
    phase x ^ (2 * Fintype.card L) = 1 :=
  hphase.pow_two_annihilator (Fintype.card L)
    (fun y => card_nsmul_eq_zero (x := y)) x

end SymPlGH.Core
