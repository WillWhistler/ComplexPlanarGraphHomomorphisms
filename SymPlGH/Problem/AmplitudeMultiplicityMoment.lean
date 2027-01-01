module

public import SymPlGH.Problem.MomentExpansion
public import SymPlGH.Problem.CommonMomentFactor
public import Mathlib
/-!
# Moments of amplitude-level multiplicity lifts

In the amplitude-removal construction, each colour at level `a` is repeated `ν a` times and its
amplitude is replaced by its torsion part. The new degree moment is
the sum of the old torsion powers weighted by those multiplicities.
All fibres are finite and copies remain distinct even when their
amplitudes agree.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open scoped BigOperators Classical

variable {K : Type} [Field K]
variable {m n : ℕ} {Fibre : Fin m → Type}
variable [∀ c, Fintype (Fibre c)]

/-- Copies of each original fibre colour indexed by its level
multiplicity. A zero multiplicity removes that colour. -/
abbrev MultiplicityFibre
    (level : ∀ c, Fibre c → Fin n) (ν : Fin n → ℕ)
    (c : Fin m) : Type :=
  Σ x : Fibre c, Fin (ν (level c x))

/-- The lift forgets the copy index when reading the torsion amplitude. -/
def multiplicityAmplitude
    (level : ∀ c, Fibre c → Fin n) (ν : Fin n → ℕ)
    (torsion : ∀ c, Fibre c → K)
    (c : Fin m) (x : MultiplicityFibre level ν c) : K :=
  torsion c x.1

/-- The exact degree moment of a multiplicity lift, including degree
zero and multiplicity zero. -/
theorem multiplicityMoment_eq_fibreSum
    (level : ∀ c, Fibre c → Fin n) (ν : Fin n → ℕ)
    (torsion : ∀ c, Fibre c → K)
    (c : Fin m) (degree : ℕ) :
    momentExpansionWeight (multiplicityAmplitude level ν torsion) c degree =
      ∑ x : Fibre c,
        (ν (level c x) : K) * torsion c x ^ degree := by
  classical
  simp only [momentExpansionWeight, multiplicityAmplitude,
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  simp

/-- Coefficient of one level in the torsion moment at a quotient
colour and degree. -/
noncomputable def levelMomentCoefficient
    (level : ∀ c, Fibre c → Fin n)
    (torsion : ∀ c, Fibre c → K)
    (c : Fin m) (degree : ℕ) (a : Fin n) : K :=
  ∑ x : Fibre c,
    if level c x = a then torsion c x ^ degree else 0

/-- Regroup the repeated-fibre moment by amplitude level. -/
theorem multiplicityMoment_eq_levelSum
    (level : ∀ c, Fibre c → Fin n) (ν : Fin n → ℕ)
    (torsion : ∀ c, Fibre c → K)
    (c : Fin m) (degree : ℕ) :
    momentExpansionWeight (multiplicityAmplitude level ν torsion) c degree =
      ∑ a : Fin n, (ν a : K) *
        levelMomentCoefficient level torsion c degree a := by
  rw [multiplicityMoment_eq_fibreSum]
  simp only [levelMomentCoefficient, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [mul_ite]

/-- The original amplitude is a torsion part times one base for its
level. -/
def amplitudeWithLevel
    (level : ∀ c, Fibre c → Fin n)
    (torsion : ∀ c, Fibre c → K)
    (base : Fin n → K) (c : Fin m) (x : Fibre c) : K :=
  torsion c x * base (level c x)

/-- The original moment groups by the same level coefficients, with
one degree power of the level base. -/
theorem amplitudeWithLevel_moment_eq_levelSum
    (level : ∀ c, Fibre c → Fin n)
    (torsion : ∀ c, Fibre c → K)
    (base : Fin n → K) (c : Fin m) (degree : ℕ) :
    momentExpansionWeight (amplitudeWithLevel level torsion base) c degree =
      ∑ a : Fin n,
        levelMomentCoefficient level torsion c degree a *
          base a ^ degree := by
  classical
  simp only [momentExpansionWeight, amplitudeWithLevel, mul_pow,
    levelMomentCoefficient, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

/-- Scalar profile of a multiplicity lift at one incidence degree. -/
noncomputable def multiplicityProfileScalar
    (h : ℕ) (hh : 0 < h)
    (profile : Fin h → Fin n → K)
    (ν : Fin n → ℕ) (degree : ℕ) : K :=
  ∑ a : Fin n,
    (ν a : K) * profile ⟨degree % h, Nat.mod_lt _ hh⟩ a

/-- Scalar profile of the original amplitude levels at one degree. -/
noncomputable def amplitudeProfileScalar
    (h : ℕ) (hh : 0 < h)
    (profile : Fin h → Fin n → K)
    (base : Fin n → K) (degree : ℕ) : K :=
  ∑ a : Fin n,
    profile ⟨degree % h, Nat.mod_lt _ hh⟩ a * base a ^ degree

/-- Every nonzero residue profile survives the chosen level
multiplicities. Inactive profiles impose no condition. -/
def AdmissibleProfileMultiplicity
    {h : ℕ} (profile : Fin h → Fin n → K)
    (ν : Fin n → ℕ) : Prop :=
  ∀ r : Fin h,
    (∃ a : Fin n, profile r a ≠ 0) →
      (∑ a : Fin n, profile r a * (ν a : K)) ≠ 0

/-- Admissibility gives the one-way zero implication required for
recovery from the lifted matrix. Original amplitude cancellation may
create additional zeros, and does not affect this implication. -/
theorem amplitudeProfileScalar_zero_of_multiplicity_zero
    (h : ℕ) (hh : 0 < h)
    (profile : Fin h → Fin n → K)
    (ν : Fin n → ℕ)
    (hadmissible : AdmissibleProfileMultiplicity profile ν)
    (base : Fin n → K) (degree : ℕ)
    (ht : multiplicityProfileScalar h hh profile ν degree = 0) :
    amplitudeProfileScalar h hh profile base degree = 0 := by
  let r : Fin h := ⟨degree % h, Nat.mod_lt _ hh⟩
  have ht' : (∑ a : Fin n, profile r a * (ν a : K)) = 0 := by
    simpa [multiplicityProfileScalar, r, mul_comm] using ht
  by_cases hactive : ∃ a : Fin n, profile r a ≠ 0
  · exact False.elim ((hadmissible r hactive) ht')
  · have hall : ∀ a : Fin n, profile r a = 0 := by
      intro a
      by_contra ha
      exact hactive ⟨a, ha⟩
    simp [amplitudeProfileScalar, r, hall]

/-- The common phase-profile hypothesis makes the lifted moment one
shared scalar times the quotient-colour phase. -/
theorem multiplicityMoment_eq_phase_profile
    (level : ∀ c, Fibre c → Fin n)
    (torsion : ∀ c, Fibre c → K)
    (ν : Fin n → ℕ)
    (h : ℕ) (hh : 0 < h)
    (profile : Fin h → Fin n → K)
    (phase : Fin m → ℕ → K)
    (hprofile : ∀ c degree a,
      levelMomentCoefficient level torsion c degree a =
        phase c degree *
          profile ⟨degree % h, Nat.mod_lt _ hh⟩ a)
    (c : Fin m) (degree : ℕ) :
    momentExpansionWeight (multiplicityAmplitude level ν torsion) c degree =
      phase c degree *
        multiplicityProfileScalar h hh profile ν degree := by
  rw [multiplicityMoment_eq_levelSum]
  unfold multiplicityProfileScalar
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [hprofile]
  ring

/-- The same hypothesis factors the original amplitude moment through
its degree-dependent scalar profile. -/
theorem amplitudeWithLevel_moment_eq_phase_profile
    (level : ∀ c, Fibre c → Fin n)
    (torsion : ∀ c, Fibre c → K)
    (base : Fin n → K)
    (h : ℕ) (hh : 0 < h)
    (profile : Fin h → Fin n → K)
    (phase : Fin m → ℕ → K)
    (hprofile : ∀ c degree a,
      levelMomentCoefficient level torsion c degree a =
        phase c degree *
          profile ⟨degree % h, Nat.mod_lt _ hh⟩ a)
    (c : Fin m) (degree : ℕ) :
    momentExpansionWeight (amplitudeWithLevel level torsion base) c degree =
      phase c degree *
        amplitudeProfileScalar h hh profile base degree := by
  rw [amplitudeWithLevel_moment_eq_levelSum]
  unfold amplitudeProfileScalar
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [hprofile]
  ring

end SymPlGH.GHStatement
