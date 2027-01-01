module

public import SymPlGH.Problem.TwoSorted.TwoSortedOneShoreDegreeFactor
public import SymPlGH.Problem.AmplitudeMultiplicityMoment
public import SymPlGH.Problem.RegularLaurentPoint

/-!
# Degree factors for one-shore amplitude removal

The left colours are numbered as a disjoint union of class fibres.
The original amplitude at a level, and the number of copies retained
at that level, give two local scalar profiles. The right physical
colours and their amplitudes are shared by the two matrices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement (MultiplicityFibre levelMomentCoefficient momentExpansionWeight
  amplitudeWithLevel multiplicityAmplitude amplitudeProfileScalar multiplicityProfileScalar)
open scoped BigOperators Classical

/-- Fixed class fibres and the Fourier factorization on the shore
whose non-torsion amplitudes are being removed. -/
structure LeftAmplitudeChart (field : ExactFieldPresentation) (l n h : ℕ)
    {c : ℕ} (Fibre : Fin c → Type) [∀ i, Fintype (Fibre i)] where
  positive : 0 < h
  colours : Fin l ≃ (Σ i, Fibre i)
  level : ∀ i, Fibre i → Fin n
  torsion : ∀ i, Fibre i → field.K
  profile : Fin h → Fin n → field.K
  gauge : Fin c → ℕ → field.K
  factor : ∀ i degree a,
    levelMomentCoefficient level torsion i degree a =
      gauge i degree * profile ⟨degree % h, Nat.mod_lt _ positive⟩ a

private theorem classMoment_numberedFibres
    {K : Type} [Field K] {l c : ℕ}
    {Fibre : Fin c → Type} [∀ i, Fintype (Fibre i)]
    (colour : Fin l ≃ (Σ i, Fibre i)) (weight : ∀ i, Fibre i → K)
    (i : Fin c) (degree : ℕ) :
    classMoment (fun x => (colour x).1) (fun x => weight (colour x).1 (colour x).2) i degree =
      momentExpansionWeight weight i degree := by
  unfold classMoment momentExpansionWeight
  have sumReindex := Fintype.sum_equiv colour
    (fun x => if (colour x).1 = i then weight (colour x).1 (colour x).2 ^ degree else 0)
    (fun x => if x.1 = i then weight x.1 x.2 ^ degree else 0) (fun _ => rfl)
  rw [sumReindex, Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

namespace LeftAmplitudeChart

variable {field : ExactFieldPresentation} {l n h c : ℕ}
    {Fibre : Fin c → Type} [∀ i, Fintype (Fibre i)] (D : LeftAmplitudeChart field l n h Fibre)
variable {r d : ℕ} (rightClass : Fin r → Fin d) (rightWeight : Fin r → field.K)
    (core : Fin c → Fin d → field.K)

/-- The rectangular block with the supplied amplitudes at the fixed
left levels. -/
def amplitudePresentation (base : Fin n → field.K) : Presentation l r :=
  phasedPresentation field (fun x => (D.colours x).1) rightClass core
    (fun x => amplitudeWithLevel D.level D.torsion base (D.colours x).1 (D.colours x).2)
    rightWeight [] []

/-- Repeat each original left colour by the multiplicity of its level,
keeping its torsion phase. A zero multiplicity deletes that colour. -/
def liftPresentation {m : ℕ} (ν : Fin n → ℕ)
    (numbering : Fin m ≃ (Σ i, MultiplicityFibre D.level ν i)) : Presentation m r :=
  phasedPresentation field (fun x => (numbering x).1) rightClass core
    (fun x => multiplicityAmplitude D.level ν D.torsion (numbering x).1 (numbering x).2)
    rightWeight [] []

/-- The bare value of the amplitude presentation factors as a left degree product of amplitude
    profile scalars times the left degree quotient value. -/
theorem amplitudeValue_eq_degreeFactor (base : Fin n → field.K) (input : PlaneInput) :
    bareValue (D.amplitudePresentation rightClass rightWeight core base) input =
      leftDegreeProduct (amplitudeProfileScalar h D.positive D.profile base) input *
        leftDegreeQuotientValue rightClass rightWeight core (fun degree i => D.gauge i degree) input := by
  refine bareValue_eq_leftDegreeFactor (D.amplitudePresentation rightClass rightWeight core base)
    (fun x => (D.colours x).1) rightClass core
    (fun x => amplitudeWithLevel D.level D.torsion base (D.colours x).1 (D.colours x).2)
    rightWeight (fun _ _ => rfl) (amplitudeProfileScalar h D.positive D.profile base)
    (fun degree i => D.gauge i degree) ?_ input
  intro degree i
  exact (classMoment_numberedFibres D.colours _ i degree).trans
    ((SymPlGH.GHStatement.amplitudeWithLevel_moment_eq_phase_profile
      D.level D.torsion base h D.positive D.profile D.gauge D.factor i degree).trans (mul_comm _ _))

/-- The bare value of the multiplicity lift presentation factors as a left degree product of
    multiplicity profile scalars times the left degree quotient value. -/
theorem liftValue_eq_degreeFactor {m : ℕ} (ν : Fin n → ℕ)
    (numbering : Fin m ≃ (Σ i, MultiplicityFibre D.level ν i)) (input : PlaneInput) :
    bareValue (D.liftPresentation rightClass rightWeight core ν numbering) input =
      leftDegreeProduct (multiplicityProfileScalar h D.positive D.profile ν) input *
        leftDegreeQuotientValue rightClass rightWeight core (fun degree i => D.gauge i degree) input := by
  refine bareValue_eq_leftDegreeFactor (D.liftPresentation rightClass rightWeight core ν numbering)
    (fun x => (numbering x).1) rightClass core
    (fun x => multiplicityAmplitude D.level ν D.torsion (numbering x).1 (numbering x).2)
    rightWeight (fun _ _ => rfl) (multiplicityProfileScalar h D.positive D.profile ν)
    (fun degree i => D.gauge i degree) ?_ input
  intro degree i
  exact (classMoment_numberedFibres numbering _ i degree).trans
    ((SymPlGH.GHStatement.multiplicityMoment_eq_phase_profile
      D.level D.torsion ν h D.positive D.profile D.gauge D.factor i degree).trans (mul_comm _ _))

/-- A regular base has nonzero common scalar at every degree with an
active residue profile. -/
def RegularBase (base : Fin n → field.K) : Prop :=
  ∀ degree, (∃ a, D.profile ⟨degree % h, Nat.mod_lt _ D.positive⟩ a ≠ 0) →
    amplitudeProfileScalar h D.positive D.profile base degree ≠ 0

/-- For a regular base, the multiplicity profile scalar vanishes in every degree where the
    amplitude profile scalar vanishes. -/
theorem multiplicityScalar_zero_of_regular_zero (ν : Fin n → ℕ)
    (base : Fin n → field.K) (regular : D.RegularBase base)
    (degree : ℕ) (zero : amplitudeProfileScalar h D.positive D.profile base degree = 0) :
    multiplicityProfileScalar h D.positive D.profile ν degree = 0 := by
  have inactive : ∀ a, D.profile ⟨degree % h, Nat.mod_lt _ D.positive⟩ a = 0 := by
    intro a
    by_contra live
    exact regular degree ⟨a, live⟩ zero
  simp [multiplicityProfileScalar, inactive]

end LeftAmplitudeChart

end SymPlGH.TwoSorted
