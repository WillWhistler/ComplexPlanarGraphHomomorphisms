module

public import SymPlGH.Structure.Lift.OrdinaryReverse

/-!
# The block without magnitudes, for any admissible multiplicities

Section 20. The library builds the block without magnitudes with
the multiplicities `ν_a = (D L_a)^k` (`OrdinaryLift.Input.lift`). This file
allows any multiplicities that are admissible for the common residue
profile of the block.

* Two lifts of one block with different multiplicities have proportional
  values: at a vertex of degree `d` the factor is the ratio of the two
  multiplicity scalars `∑_a ν_a p(d)_a`. Admissibility makes the ratio
  defined wherever the value can be nonzero, so each lift is computed from
  the other in polynomial time (`swapQuery`).
* Ordinary mode: the lift `liftWith ν` with admissible `ν` has the value
  identity of Section 20 (`value_eq_liftWith`), polynomial time descends
  from it (`fp_of_liftWith`) and hardness ascends from it
  (`hard_of_liftWith`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FormHardness

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly
open PlanarHom.Complexity SymPlGH.Reduction.Exact SymPlGH.Complexity
open scoped BigOperators Classical

/-- If one admissible multiplicity scalar vanishes at a degree, the residue
profile vanishes there, and so does the scalar of any other multiplicity. -/
theorem multiplicityProfileScalar_zero_of_admissible {K : Type} [Field K] {n h : ℕ}
    (hh : 0 < h) (profile : Fin h → Fin n → K) (ν ν' : Fin n → ℕ)
    (admissible : AdmissibleProfileMultiplicity profile ν') (degree : ℕ)
    (zero : multiplicityProfileScalar h hh profile ν' degree = 0) :
    multiplicityProfileScalar h hh profile ν degree = 0 := by
  let r : Fin h := ⟨degree % h, Nat.mod_lt _ hh⟩
  have zero' : (∑ a : Fin n, profile r a * (ν' a : K)) = 0 := by
    simpa [multiplicityProfileScalar, r, mul_comm] using zero
  have hall : ∀ a : Fin n, profile r a = 0 := by
    intro a
    by_contra ha
    exact admissible r ⟨a, ha⟩ zero'
  simp [multiplicityProfileScalar, r, hall]

variable {q n : ℕ} (P : Presentation q)
  (level : ∀ c : Fin (Fintype.card (TwinClass P.interaction)),
    TwinFiber P.interaction c → Fin n)
  (torsion : ∀ c : Fin (Fintype.card (TwinClass P.interaction)),
    TwinFiber P.interaction c → P.field.K)
  (h : ℕ) (hh : 0 < h) (profile : Fin h → Fin n → P.field.K)
  (phase : Fin (Fintype.card (TwinClass P.interaction)) → ℕ → P.field.K)
  (hprofile : ∀ c degree a,
    levelMomentCoefficient level torsion c degree a =
      phase c degree * profile ⟨degree % h, Nat.mod_lt _ hh⟩ a)

include hprofile in
/-- The value of a lift is the product over vertices of the multiplicity
scalar at the degree, times a value that does not depend on the
multiplicities. -/
theorem value_lift_eq_product (ν : Fin n → ℕ) (input : PlaneGraphInput) :
    value (amplitudeMultiplicityCanonicalPresentation P level ν torsion) input =
      degreeScalarProduct (twinQuotientPresentation P)
          (multiplicityProfileScalar h hh profile ν) input *
        degreeWeightedValue (twinQuotientPresentation P) phase input := by
  rw [amplitudeMultiplicityPresentation_value]
  have e : momentExpansionWeight (multiplicityAmplitude level ν torsion) =
      fun c d => phase c d * multiplicityProfileScalar h hh profile ν d :=
    funext fun c => funext fun d =>
      multiplicityMoment_eq_phase_profile level torsion ν h hh profile phase hprofile c d
  rw [e, degreeWeightedValue_commonFactor]

include phase hprofile in
/-- **Changing the multiplicities.** For admissible `ν'`, the value of the
lift with multiplicities `ν` is the value of the lift with `ν'` times the
product over vertices of the ratio of the two multiplicity scalars, and is
zero where the scalar of `ν'` vanishes at some vertex. -/
theorem value_lift_swap (ν ν' : Fin n → ℕ)
    (admissible : AdmissibleProfileMultiplicity profile ν') (input : PlaneGraphInput) :
    value (amplitudeMultiplicityCanonicalPresentation P level ν torsion) input =
      if degreeScalarProduct (twinQuotientPresentation P)
          (multiplicityProfileScalar h hh profile ν') input = 0 then 0
      else degreeScalarProduct (twinQuotientPresentation P)
          (multiplicityProfileScalar h hh profile ν) input /
        degreeScalarProduct (twinQuotientPresentation P)
          (multiplicityProfileScalar h hh profile ν') input *
        value (amplitudeMultiplicityCanonicalPresentation P level ν' torsion) input := by
  rw [value_lift_eq_product P level torsion h hh profile phase hprofile ν,
    value_lift_eq_product P level torsion h hh profile phase hprofile ν']
  by_cases live : degreeScalarProduct (twinQuotientPresentation P)
      (multiplicityProfileScalar h hh profile ν') input = 0
  · rw [ite_eq_left live]
    obtain ⟨v, mem, hv⟩ := Finset.prod_eq_zero_iff.mp live
    have : degreeScalarProduct (twinQuotientPresentation P)
        (multiplicityProfileScalar h hh profile ν) input = 0 :=
      Finset.prod_eq_zero mem
        (multiplicityProfileScalar_zero_of_admissible hh profile ν ν' admissible _ hv)
    rw [this, zero_mul]
  · rw [ite_eq_right live]
    field_simp

include hh phase hprofile in
/-- One query of the lift with admissible multiplicities `ν'` computes the
lift with multiplicities `ν`. -/
def swapQuery (ν ν' : Fin n → ℕ) (admissible : AdmissibleProfileMultiplicity profile ν') :
    StructuredFiniteQuery publicInputBits.toFinEncoding publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value (amplitudeMultiplicityCanonicalPresentation P level ν torsion))
      (value (amplitudeMultiplicityCanonicalPresentation P level ν' torsion)) :=
  zeroAwareScalarStructuredFiniteQuery P.field
    (degreeScalarProduct (twinQuotientPresentation P) (multiplicityProfileScalar h hh profile ν))
    (degreeScalarProduct (twinQuotientPresentation P) (multiplicityProfileScalar h hh profile ν'))
    (multiplicityProfileScalar_product_publicFP (twinQuotientPresentation P) h hh profile ν)
    (multiplicityProfileScalar_product_publicFP (twinQuotientPresentation P) h hh profile ν')
    _ _ (value_lift_swap P level torsion h hh profile phase hprofile ν ν' admissible)

include hh phase hprofile in
/-- Hardness passes from the lift with multiplicities `ν` to the lift with
admissible multiplicities `ν'`. -/
theorem hard_swap (ν ν' : Fin n → ℕ) (admissible : AdmissibleProfileMultiplicity profile ν')
    (hard : IsTuringHard (amplitudeMultiplicityCanonicalPresentation P level ν torsion)) :
    IsTuringHard (amplitudeMultiplicityCanonicalPresentation P level ν' torsion) := by
  have hfamily := (isTuringHard_iff_structuredGHAdaptive _).mp hard
  apply (isTuringHard_iff_structuredGHAdaptive _).mpr
  intro problem
  obtain ⟨outer⟩ := hfamily problem
  exact ⟨outer.compOfOracleOutputSize
    (swapQuery P level torsion h hh profile phase hprofile ν ν' admissible) ([] : List Bool)
    (ghFieldValue_polynomialOutputSize _)⟩

end SymPlGH.Paper.FormHardness

namespace SymPlGH.Structure.OrdinaryLift.Input

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Paper.FormHardness
open scoped BigOperators Classical

variable {q : ℕ} (I : Input q) (ν : Fin I.n → ℕ) (hν : AdmissibleProfileMultiplicity I.p ν)

/-- The record of the forward step of Section 20 (ordinary mode) with the
multiplicities `ν` in place of `(D L_a)^k`. -/
def dataWith : CanonicalAmplitudeLiftData I.P I.n I.h :=
  m1Lift I.P I.h_pos (fun _ x => I.levIdx x.val) (fun a => ((I.b a : ℚ) : I.P.field.K)) ν
    (fun _ x => I.ξ x.val) (fun _ x => I.ξ_pow_h x.val) (fun c => ((I.u c : ℚ) : I.P.field.K))
    I.ω I.p
    (by
      intro c x
      change twinAmplitude I.M x.val = _
      have hu : I.u c = I.unit x.val := by
        have := I.u_index x.val
        rw [x.2] at this
        exact this
      rw [← lam, I.lam_eq, I.β_split, I.b_levIdx, hu]
      have : CharZero I.P.field.K := algebraRat.charZero _
      push_cast
      ring)
    (fun c r a => I.coefK_eq c r a) hν

/-- **The block without magnitudes, with multiplicities `ν`**: every colour
is taken `ν_a` times, `a` its level, and the entries are divided by the two
bases. -/
abbrev liftWith := (I.dataWith ν hν).presentation I.P

/-- The declared lift is the lift with the multiplicities `(D L_a)^k`. -/
theorem lift_eq_liftWith : I.lift = I.liftWith I.ν I.admissible := rfl

/-- **The value identity of Section 20 for any admissible multiplicities.**
The value of the block is the value of the lift times a product over
vertices of a factor depending only on the degree; it is zero where the
multiplicity scalar vanishes at some vertex. -/
theorem value_eq_liftWith (input : PlaneGraphInput) :
    SymPlGH.GHStatement.value I.P input =
      if degreeScalarProduct (twinQuotientPresentation I.P)
          (multiplicityProfileScalar I.h I.h_pos I.p ν) input = 0 then 0
      else degreeScalarProduct (twinQuotientPresentation I.P)
          (amplitudeProfileScalar I.h I.h_pos I.p (fun a => ((I.b a : ℚ) : I.P.field.K))) input /
        degreeScalarProduct (twinQuotientPresentation I.P)
          (multiplicityProfileScalar I.h I.h_pos I.p ν) input *
        SymPlGH.GHStatement.value (I.liftWith ν hν) input :=
  (I.dataWith ν hν).value_recovery I.P input

/-- **Polynomial time descends from the lift with any admissible
multiplicities** (Section 20). -/
theorem fp_of_liftWith (fp : HasPolynomialTimeAlgorithm (I.liftWith ν hν)) :
    HasPolynomialTimeAlgorithm I.P :=
  (I.dataWith ν hν).algorithm_transfer I.P fp

/-- **Hardness ascends from the lift with any admissible multiplicities**
(Lemmas 20.4 and 20.5): the lift with `ν` reduces to the lift with `(D L_a)^k`, which
reduces to the block. -/
theorem hard_of_liftWith (hard : IsTuringHard (I.liftWith ν hν)) : IsTuringHard I.P :=
  ordinaryLiftReverse I
    (hard_swap I.P (I.dataWith ν hν).level (I.dataWith ν hν).torsion I.h I.h_pos I.p
      (I.dataWith ν hν).phase (I.dataWith ν hν).profile_factor ν I.ν I.admissible hard)

/-- Both transfers between the block and its lift with admissible
multiplicities `ν`. -/
theorem transfers_liftWith :
    (HasPolynomialTimeAlgorithm (I.liftWith ν hν) → HasPolynomialTimeAlgorithm I.P) ∧
      (IsTuringHard (I.liftWith ν hν) → IsTuringHard I.P) :=
  ⟨I.fp_of_liftWith ν hν, I.hard_of_liftWith ν hν⟩

end SymPlGH.Structure.OrdinaryLift.Input

end
