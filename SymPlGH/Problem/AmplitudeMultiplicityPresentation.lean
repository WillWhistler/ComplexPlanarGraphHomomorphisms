module

public import SymPlGH.Problem.AmplitudeMultiplicityValue
public import SymPlGH.Problem.MomentExpansionMeasure

/-!
# Public GH presentation of an amplitude multiplicity lift

The repeated finite fibres are numbered as a fixed ordinary GH matrix
over the same exact field as the quotient. The public plane input and
answer encodings are unchanged. A nonempty repeated fibre preserves
its reduced quotient class when its amplitudes are nonzero.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped Classical

variable {m n : ℕ} {Fibre : Fin m → Type}

variable [∀ c, Fintype (Fibre c)]

/-- Original amplitude-level matrix as a fixed public presentation. -/
noncomputable abbrev amplitudeWithLevelPresentation
    (P : Presentation m)
    (level : ∀ c, Fibre c → Fin n)
    (torsion : ∀ c, Fibre c → P.field.K)
    (base : Fin n → P.field.K) :
    Presentation (Fintype.card (MomentExpansionColor Fibre)) :=
  momentExpansionPresentation P
    (amplitudeWithLevel level torsion base)

/-- Every colour at level `a` is repeated `ν a` times, using its
torsion amplitude and the same quotient interaction. -/
noncomputable abbrev amplitudeMultiplicityPresentation
    (P : Presentation m)
    (level : ∀ c, Fibre c → Fin n)
    (ν : Fin n → ℕ)
    (torsion : ∀ c, Fibre c → P.field.K) :
    Presentation
      (Fintype.card
        (MomentExpansionColor (MultiplicityFibre level ν))) :=
  momentExpansionPresentation P
    (multiplicityAmplitude level ν torsion)

/-- The amplitude presentation with levels has the degree-weighted value of the moment expansion
    weight of the levelled amplitude. -/
theorem amplitudeWithLevelPresentation_value
    (P : Presentation m)
    (level : ∀ c, Fibre c → Fin n)
    (torsion : ∀ c, Fibre c → P.field.K)
    (base : Fin n → P.field.K)
    (input : PlaneGraphInput) :
    value (amplitudeWithLevelPresentation P level torsion base) input =
      degreeWeightedValue P
        (momentExpansionWeight
          (amplitudeWithLevel level torsion base)) input :=
  momentExpansionPresentation_value_eq_weighted P _ input

/-- The amplitude multiplicity presentation has the degree-weighted value of the moment expansion
    weight of the multiplicity amplitude. -/
theorem amplitudeMultiplicityPresentation_value
    (P : Presentation m)
    (level : ∀ c, Fibre c → Fin n)
    (ν : Fin n → ℕ)
    (torsion : ∀ c, Fibre c → P.field.K)
    (input : PlaneGraphInput) :
    value (amplitudeMultiplicityPresentation P level ν torsion) input =
      degreeWeightedValue P
        (momentExpansionWeight
          (multiplicityAmplitude level ν torsion)) input :=
  momentExpansionPresentation_value_eq_weighted P _ input

/-- The public matrix values satisfy the zero-aware recovery formula
under the exact common-profile and zero-pattern hypotheses. -/
theorem amplitudeWithLevelPresentation_value_recover
    (P : Presentation m)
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
    value (amplitudeWithLevelPresentation P level torsion base) input =
      if degreeScalarProduct P
          (multiplicityProfileScalar h hh profile ν) input = 0 then 0
      else degreeScalarProduct P
          (amplitudeProfileScalar h hh profile base) input /
        degreeScalarProduct P
          (multiplicityProfileScalar h hh profile ν) input *
        value (amplitudeMultiplicityPresentation P level ν torsion)
          input := by
  rw [amplitudeWithLevelPresentation_value,
    amplitudeMultiplicityPresentation_value]
  exact amplitudeWithLevel_value_recover_from_multiplicity P
    level torsion base ν h hh profile phase hprofile hzero input

/-- The degree-zero profile keeps every class inhabited under an
admissible multiplicity, including multiplicities supported on a
proper subset of the levels. -/
theorem multiplicityFibre_nonempty_of_admissible
    {K : Type} [Field K] [CharZero K] [∀ c, Nonempty (Fibre c)]
    (level : ∀ c, Fibre c → Fin n) (torsion : ∀ c, Fibre c → K)
    (ν : Fin n → ℕ) (h : ℕ) (hh : 0 < h)
    (profile : Fin h → Fin n → K) (phase : Fin m → ℕ → K)
    (factor : ∀ c degree a, levelMomentCoefficient level torsion c degree a =
      phase c degree * profile ⟨degree % h, Nat.mod_lt _ hh⟩ a)
    (admissible : AdmissibleProfileMultiplicity profile ν) (c : Fin m) :
    Nonempty (MultiplicityFibre level ν c) := by
  let x : Fibre c := Classical.choice inferInstance
  let a := level c x
  let zero : Fin h := ⟨0, hh⟩
  have coefficient : levelMomentCoefficient level torsion c 0 a =
      (Nat.card {v : Fibre c // level c v = a} : K) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [levelMomentCoefficient, pow_zero, Finset.sum_boole]
  have count : 0 < Nat.card {v : Fibre c // level c v = a} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨x, rfl⟩⟩, inferInstance⟩
  have coefficientLive : levelMomentCoefficient level torsion c 0 a ≠ 0 := by
    rw [coefficient]
    exact Nat.cast_ne_zero.mpr count.ne'
  have factorsLive : phase c 0 * profile zero a ≠ 0 := by
    simpa only [factor, Nat.zero_mod, zero] using coefficientLive
  have scalarLive : multiplicityProfileScalar h hh profile ν 0 ≠ 0 := by
    simpa only [multiplicityProfileScalar, Nat.zero_mod, zero, mul_comm] using
      admissible zero ⟨a, (mul_ne_zero_iff.mp factorsLive).2⟩
  have momentLive : momentExpansionWeight (multiplicityAmplitude level ν torsion) c 0 ≠ 0 := by
    rw [multiplicityMoment_eq_phase_profile level torsion ν h hh profile phase factor]
    exact mul_ne_zero (mul_ne_zero_iff.mp factorsLive).1 scalarLive
  by_contra empty
  let : IsEmpty (MultiplicityFibre level ν c) := not_nonempty_iff.mp empty
  exact momentLive (by simp [momentExpansionWeight])

/-- A nonempty repeated fibre at each reduced quotient colour
preserves all proportional-row classes. -/
theorem amplitudeMultiplicityPresentation_twinClass_card_of_fibres
    (P : Presentation m)
    (level : ∀ c, Fibre c → Fin n)
    (ν : Fin n → ℕ)
    (torsion : ∀ c, Fibre c → P.field.K)
    (present : ∀ c, Nonempty (MultiplicityFibre level ν c))
    (htorsion : ∀ c x, torsion c x ≠ 0)
    (hred : ∀ c d, RowProportional P.interaction c d → c = d) :
    Fintype.card
      (TwinClass (amplitudeMultiplicityPresentation P level ν torsion).interaction) = m := by
  let : ∀ c, Nonempty (MultiplicityFibre level ν c) := present
  exact momentExpansion_twinClass_card P
    (multiplicityAmplitude level ν torsion) (fun c x => htorsion c x.1) hred

end SymPlGH.GHStatement
