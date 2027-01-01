module

public import SymPlGH.Problem.AmplitudeMultiplicityMoment

/-!
# Plane-GH values of amplitude-level multiplicity lifts

The common finite phase profile factors both the original and lifted
quotient moment values into one shared colour-dependent GH sum and a
vertex-scalar product. The resulting recovery formula is exact under
the displayed zero-pattern hypothesis, with loops and isolates kept.
This is the value calculation;
it does not assert that either matrix is an available oracle.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped Classical

variable {m n : ℕ} (P : Presentation m)
variable {Fibre : Fin m → Type} [∀ c, Fintype (Fibre c)]

/-- If the level moment coefficients factor as a phase times a periodic profile, the amplitude
    value of an input is the degree product of the amplitude profile scalar times the
    phase-weighted value. -/
theorem amplitudeWithLevel_value_eq_profile_product
    (level : ∀ c, Fibre c → Fin n)
    (torsion : ∀ c, Fibre c → P.field.K)
    (base : Fin n → P.field.K)
    (h : ℕ) (hh : 0 < h)
    (profile : Fin h → Fin n → P.field.K)
    (phase : Fin m → ℕ → P.field.K)
    (hprofile : ∀ c degree a,
      levelMomentCoefficient level torsion c degree a =
        phase c degree *
          profile ⟨degree % h, Nat.mod_lt _ hh⟩ a)
    (input : PlaneGraphInput) :
    degreeWeightedValue P
        (momentExpansionWeight
          (amplitudeWithLevel level torsion base)) input =
      degreeScalarProduct P
          (amplitudeProfileScalar h hh profile base) input *
        degreeWeightedValue P phase input := by
  have hweight :
      momentExpansionWeight
          (amplitudeWithLevel level torsion base) =
        fun c degree => phase c degree *
          amplitudeProfileScalar h hh profile base degree := by
    funext c degree
    exact amplitudeWithLevel_moment_eq_phase_profile
      level torsion base h hh profile phase hprofile c degree
  rw [hweight]
  exact degreeWeightedValue_commonFactor P phase
    (amplitudeProfileScalar h hh profile base) input

/-- If the level moment coefficients factor as a phase times a periodic profile, the multiplicity
    value of an input is the degree product of the multiplicity profile scalar times the
    phase-weighted value. -/
theorem multiplicityValue_eq_profile_product
    (level : ∀ c, Fibre c → Fin n)
    (torsion : ∀ c, Fibre c → P.field.K)
    (ν : Fin n → ℕ)
    (h : ℕ) (hh : 0 < h)
    (profile : Fin h → Fin n → P.field.K)
    (phase : Fin m → ℕ → P.field.K)
    (hprofile : ∀ c degree a,
      levelMomentCoefficient level torsion c degree a =
        phase c degree *
          profile ⟨degree % h, Nat.mod_lt _ hh⟩ a)
    (input : PlaneGraphInput) :
    degreeWeightedValue P
        (momentExpansionWeight
          (multiplicityAmplitude level ν torsion)) input =
      degreeScalarProduct P
          (multiplicityProfileScalar h hh profile ν) input *
        degreeWeightedValue P phase input := by
  have hweight :
      momentExpansionWeight
          (multiplicityAmplitude level ν torsion) =
        fun c degree => phase c degree *
          multiplicityProfileScalar h hh profile ν degree := by
    funext c degree
    exact multiplicityMoment_eq_phase_profile
      level torsion ν h hh profile phase hprofile c degree
  rw [hweight]
  exact degreeWeightedValue_commonFactor P phase
    (multiplicityProfileScalar h hh profile ν) input

/-- Exact one-value recovery when target scalar zeros imply source zeros. This is
the semantic part of the amplitude-removal oracle reduction. -/
theorem amplitudeWithLevel_value_recover_from_multiplicity
    (level : ∀ c, Fibre c → Fin n)
    (torsion : ∀ c, Fibre c → P.field.K)
    (base : Fin n → P.field.K)
    (ν : Fin n → ℕ)
    (h : ℕ) (hh : 0 < h)
    (profile : Fin h → Fin n → P.field.K)
    (phase : Fin m → ℕ → P.field.K)
    (hprofile : ∀ c degree a,
      levelMomentCoefficient level torsion c degree a =
        phase c degree *
          profile ⟨degree % h, Nat.mod_lt _ hh⟩ a)
    (hzero : ∀ degree,
      multiplicityProfileScalar h hh profile ν degree = 0 →
        amplitudeProfileScalar h hh profile base degree = 0)
    (input : PlaneGraphInput) :
    degreeWeightedValue P
        (momentExpansionWeight
          (amplitudeWithLevel level torsion base)) input =
      if degreeScalarProduct P
          (multiplicityProfileScalar h hh profile ν) input = 0 then 0
      else degreeScalarProduct P
          (amplitudeProfileScalar h hh profile base) input /
        degreeScalarProduct P
          (multiplicityProfileScalar h hh profile ν) input *
        degreeWeightedValue P
          (momentExpansionWeight
            (multiplicityAmplitude level ν torsion)) input := by
  classical
  have hsource := amplitudeWithLevel_value_eq_profile_product P
    level torsion base h hh profile phase hprofile input
  have htarget := multiplicityValue_eq_profile_product P
    level torsion ν h hh profile phase hprofile input
  rw [hsource, htarget]
  by_cases ht : degreeScalarProduct P
      (multiplicityProfileScalar h hh profile ν) input = 0
  · have hs :=
      degreeScalarProduct_zero_of P
        (amplitudeProfileScalar h hh profile base)
        (multiplicityProfileScalar h hh profile ν) hzero input ht
    simp [ht, hs]
  · simp only [ite_eq_right ht]
    field_simp

end SymPlGH.GHStatement
