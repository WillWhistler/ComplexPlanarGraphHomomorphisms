module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticSchurShearSum
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPhaseUpdate

/-!
# Local Gram certificate for a cyclic Schur shift

The paid pivot and cross entries choose a canonical residue for the
shift.  When their values are the bicharacter entries represented by
one additive root character, that shift makes the surviving generator
orthogonal to the pivot.  This is the local premise of the exact
Schur-sum factorization.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core

/-- The fixed-prime-power shift kills the pivot pairing with one
surviving generator.  The character hypotheses are exactly the
algebraic laws of a root-power lookup; no primitive-root assumption
is needed for this cancellation. -/
theorem primePowerSchurShiftValue_polar_orthogonal
    {X : Type*} [AddCommGroup X]
    {L : AddSubgroup X} {phase : L → ℂ}
    (hphase : GroupCopyQuadraticPhase L phase)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (character : ZMod (p ^ a) → ℂ)
    (hzero : character 0 = 1)
    (hadd : ∀ x y,
      character (x + y) = character x * character y)
    (hpow : ∀ (k : ℕ) (x : ZMod (p ^ a)),
      character (k • x) = character x ^ k)
    (pivot surviving : L)
    (b c : ℕ) (hb : IsUnit (b : ZMod (p ^ a)))
    (hself : groupCopyPolarization L phase pivot pivot =
      character (b : ZMod (p ^ a)))
    (hcross : groupCopyPolarization L phase pivot surviving =
      character (c : ZMod (p ^ a))) :
    groupCopyPolarization L phase pivot
      (surviving +
        primePowerSchurShiftValue p a hp ha b c • pivot) = 1 := by
  let k := primePowerSchurShiftValue p a hp ha b c
  have hmod : (c : ZMod (p ^ a)) +
      k • (b : ZMod (p ^ a)) = 0 := by
    have hshift := primePowerSchurShiftValue_orthogonal
      p a hp ha b c hb
    simpa [k, nsmul_eq_mul, mul_comm, add_comm] using hshift
  rw [hphase.polar_add_right,
    hphase.polar_nsmul_right,
    hcross, hself]
  calc
    character (c : ZMod (p ^ a)) *
        character (b : ZMod (p ^ a)) ^ k =
      character ((c : ZMod (p ^ a)) +
        k • (b : ZMod (p ^ a))) := by
          rw [hadd, hpow]
    _ = 1 := by rw [hmod, hzero]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
