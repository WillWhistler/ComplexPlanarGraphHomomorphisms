module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSchurOrthogonality
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerPairPhaseUpdate
public import SymPlGH.Core.Finite.FiniteGroupCopyGeneratorGramSymmetry

/-!
# Local Gram certificate for a two-generator Schur shift

The paid inverse-block table supplies two canonical shift residues.
The checked modular equations cancel both pairings with a surviving
generator.  This is the even-primary pair analogue of the cyclic
orthogonality certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core

/-- A unit two-generator Gram block makes both shifted cross
pairings trivial.  The character records the root-power
interpretation of the five printed Gram residues. -/
theorem primePowerPairSchurShiftValue_polar_orthogonal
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
    (first second surviving : L)
    (b c d u v : ℕ)
    (hdelta : IsUnit
      ((b : ZMod (p ^ a)) * d -
        (c : ZMod (p ^ a)) * c))
    (hfirstFirst : groupCopyPolarization L phase
      first first = character (b : ZMod (p ^ a)))
    (hfirstSecond : groupCopyPolarization L phase
      first second = character (c : ZMod (p ^ a)))
    (hsecondSecond : groupCopyPolarization L phase
      second second = character (d : ZMod (p ^ a)))
    (hfirstSurviving : groupCopyPolarization L phase
      first surviving = character (u : ZMod (p ^ a)))
    (hsecondSurviving : groupCopyPolarization L phase
      second surviving = character (v : ZMod (p ^ a))) :
    let shift := primePowerPairSchurShiftValue
      p a hp ha b c d u v
    groupCopyPolarization L phase first
      (surviving + shift.1 • first + shift.2 • second) = 1 ∧
    groupCopyPolarization L phase second
      (surviving + shift.1 • first + shift.2 • second) = 1 := by
  let shift := primePowerPairSchurShiftValue
    p a hp ha b c d u v
  obtain ⟨hmodFirst, hmodSecond⟩ :=
    primePowerPairSchurShiftValue_orthogonal
      p a hp ha b c d u v hdelta
  have hfirstMod :
      (u : ZMod (p ^ a)) +
        shift.1 • (b : ZMod (p ^ a)) +
        shift.2 • (c : ZMod (p ^ a)) = 0 := by
    simpa [shift, nsmul_eq_mul, mul_comm,
      add_comm, add_left_comm, add_assoc] using hmodFirst
  have hsecondMod :
      (v : ZMod (p ^ a)) +
        shift.1 • (c : ZMod (p ^ a)) +
        shift.2 • (d : ZMod (p ^ a)) = 0 := by
    simpa [shift, nsmul_eq_mul, mul_comm,
      add_comm, add_left_comm, add_assoc] using hmodSecond
  have hsecondFirst : groupCopyPolarization L phase
      second first = character (c : ZMod (p ^ a)) := by
    rw [groupCopyPolarization_symm]
    exact hfirstSecond
  constructor
  · rw [hphase.polar_add_right,
      hphase.polar_add_right,
      hphase.polar_nsmul_right,
      hphase.polar_nsmul_right,
      hfirstSurviving, hfirstFirst, hfirstSecond]
    calc
      character (u : ZMod (p ^ a)) *
          character (b : ZMod (p ^ a)) ^ shift.1 *
          character (c : ZMod (p ^ a)) ^ shift.2 =
        character ((u : ZMod (p ^ a)) +
          shift.1 • (b : ZMod (p ^ a)) +
          shift.2 • (c : ZMod (p ^ a))) := by
            rw [hadd, hadd, hpow, hpow]
      _ = 1 := by rw [hfirstMod, hzero]
  · rw [hphase.polar_add_right,
      hphase.polar_add_right,
      hphase.polar_nsmul_right,
      hphase.polar_nsmul_right,
      hsecondSurviving, hsecondFirst, hsecondSecond]
    calc
      character (v : ZMod (p ^ a)) *
          character (c : ZMod (p ^ a)) ^ shift.1 *
          character (d : ZMod (p ^ a)) ^ shift.2 =
        character ((v : ZMod (p ^ a)) +
          shift.1 • (c : ZMod (p ^ a)) +
          shift.2 • (d : ZMod (p ^ a))) := by
            rw [hadd, hadd, hpow, hpow]
      _ = 1 := by rw [hsecondMod, hzero]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
