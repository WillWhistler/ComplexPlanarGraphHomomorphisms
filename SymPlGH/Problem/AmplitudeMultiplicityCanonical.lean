module

public import SymPlGH.Problem.AmplitudeMultiplicityPresentation
public import SymPlGH.Problem.Twin.TwinExpansion

/-!
# Amplitude lift of a canonical GH twin presentation

An original fixed GH matrix whose canonical twin amplitudes split into
torsion factors and level bases is exactly the corresponding original
level presentation. The multiplicity lift is therefore a public GH
matrix over the same exact field, with a checked one-value recovery
equation under the common-profile and scalar-zero hypotheses.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped Classical

variable {q n : ℕ} (P : Presentation q)

/-- Original GH value in the supplied torsion/level coordinates. -/
theorem value_eq_amplitudeWithLevelPresentation
    (level : ∀ c : Fin (Fintype.card (TwinClass P.interaction)),
      TwinFiber P.interaction c → Fin n)
    (torsion : ∀ c : Fin (Fintype.card (TwinClass P.interaction)),
      TwinFiber P.interaction c → P.field.K)
    (base : Fin n → P.field.K)
    (hfactor : ∀ c x,
      twinFibreAmplitude P.interaction c x =
        torsion c x * base (level c x))
    (input : PlaneGraphInput) :
    value P input =
      value (amplitudeWithLevelPresentation
        (twinQuotientPresentation P) level torsion base) input := by
  rw [value_eq_canonicalTwinFibreMoment P input,
    amplitudeWithLevelPresentation_value]
  have hAmplitude :
      twinFibreAmplitude P.interaction =
        amplitudeWithLevel level torsion base := by
    funext c x
    exact hfactor c x
  rw [hAmplitude]

/-- The canonical amplitude multiplicity lift as one public fixed
exact-field GH presentation. -/
noncomputable abbrev amplitudeMultiplicityCanonicalPresentation
    (level : ∀ c : Fin (Fintype.card (TwinClass P.interaction)),
      TwinFiber P.interaction c → Fin n)
    (ν : Fin n → ℕ)
    (torsion : ∀ c : Fin (Fintype.card (TwinClass P.interaction)),
      TwinFiber P.interaction c → P.field.K) :=
  amplitudeMultiplicityPresentation
    (twinQuotientPresentation P) level ν torsion

/-- The direct value recovery from the lifted public GH oracle. The
zero-pattern premise is retained explicitly, including degree zero. -/
theorem value_recover_from_amplitudeMultiplicity
    (level : ∀ c : Fin (Fintype.card (TwinClass P.interaction)),
      TwinFiber P.interaction c → Fin n)
    (torsion : ∀ c : Fin (Fintype.card (TwinClass P.interaction)),
      TwinFiber P.interaction c → P.field.K)
    (base : Fin n → P.field.K)
    (ν : Fin n → ℕ)
    (hfactor : ∀ c x,
      twinFibreAmplitude P.interaction c x =
        torsion c x * base (level c x))
    (h : ℕ) (hh : 0 < h)
    (profile : Fin h → Fin n → P.field.K)
    (phase : Fin (Fintype.card (TwinClass P.interaction)) →
      ℕ → P.field.K)
    (hprofile : ∀ c degree a,
      levelMomentCoefficient level torsion c degree a =
        phase c degree *
          profile ⟨degree % h, Nat.mod_lt _ hh⟩ a)
    (hzero : ∀ degree,
      multiplicityProfileScalar h hh profile ν degree = 0 →
        amplitudeProfileScalar h hh profile base degree = 0)
    (input : PlaneGraphInput) :
    value P input =
      if degreeScalarProduct (twinQuotientPresentation P)
          (multiplicityProfileScalar h hh profile ν) input = 0 then 0
      else degreeScalarProduct (twinQuotientPresentation P)
          (amplitudeProfileScalar h hh profile base) input /
        degreeScalarProduct (twinQuotientPresentation P)
          (multiplicityProfileScalar h hh profile ν) input *
        value (amplitudeMultiplicityCanonicalPresentation P
          level ν torsion) input := by
  rw [value_eq_amplitudeWithLevelPresentation P
    level torsion base hfactor input]
  exact amplitudeWithLevelPresentation_value_recover
    (twinQuotientPresentation P) level torsion base ν
    h hh profile phase hprofile hzero input

end SymPlGH.GHStatement
