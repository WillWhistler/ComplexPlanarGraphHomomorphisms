module

public import SymPlGH.Problem.AmplitudeMultiplicityFiniteQuery

/-!
# Reverse amplitude lift through a regularized profile

At a supplied regularized amplitude base, every active residue profile
stays nonzero at every degree. The multiplicity lift then reduces by
one same-graph exact query to the corresponding regularized GH matrix.
The separate reduction from that regularized matrix to the original
matrix is a stated resource.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Reduction.Exact
open SymPlGH.Complexity
open scoped Classical

variable {q n h : ℕ} (P : Presentation q)
  (D : CanonicalAmplitudeLiftData P n h)

/-- The exact public matrix at a supplied regularized amplitude base. -/
noncomputable abbrev CanonicalAmplitudeLiftData.regularizedPresentation
    (regularBase : Fin n → P.field.K) :=
  amplitudeWithLevelPresentation (twinQuotientPresentation P)
    D.level D.torsion regularBase

/-- A regular base separates every nonzero profile at every incidence
degree. Degree zero is included to account for isolated vertices. -/
def CanonicalAmplitudeLiftData.RegularBase
    (regularBase : Fin n → P.field.K) : Prop :=
  ∀ degree,
    (∃ a : Fin n,
      D.profile ⟨degree % h, Nat.mod_lt _ D.hh⟩ a ≠ 0) →
      amplitudeProfileScalar h D.hh D.profile regularBase degree ≠ 0

/-- Zero of the regularized scalar implies zero of the lifted scalar;
the original amplitude scalar need not share this zero set. -/
theorem CanonicalAmplitudeLiftData.multiplicityScalar_zero_of_regular_zero
    (regularBase : Fin n → P.field.K)
    (hregular : D.RegularBase P regularBase)
    (degree : ℕ)
    (hzero : amplitudeProfileScalar h D.hh D.profile
      regularBase degree = 0) :
    multiplicityProfileScalar h D.hh D.profile
      D.multiplicity degree = 0 := by
  let r : Fin h := ⟨degree % h, Nat.mod_lt _ D.hh⟩
  by_cases hactive : ∃ a : Fin n, D.profile r a ≠ 0
  · exact False.elim ((hregular degree hactive) hzero)
  · have hall : ∀ a : Fin n, D.profile r a = 0 := by
      intro a
      by_contra ha
      exact hactive ⟨a, ha⟩
    simp [multiplicityProfileScalar, r, hall]

/-- Exact value recovery of the multiplicity lift from the
regularized public matrix, including inactive residues and isolates. -/
theorem CanonicalAmplitudeLiftData.value_recover_from_regularized
    (regularBase : Fin n → P.field.K)
    (hregular : D.RegularBase P regularBase)
    (input : PlaneGraphInput) :
    value (D.presentation P) input =
      if degreeScalarProduct (twinQuotientPresentation P)
          (amplitudeProfileScalar h D.hh D.profile regularBase)
            input = 0 then 0
      else degreeScalarProduct (twinQuotientPresentation P)
          (multiplicityProfileScalar h D.hh D.profile D.multiplicity)
            input /
        degreeScalarProduct (twinQuotientPresentation P)
          (amplitudeProfileScalar h D.hh D.profile regularBase)
            input *
        value (D.regularizedPresentation P regularBase) input := by
  let Q := twinQuotientPresentation P
  let s := multiplicityProfileScalar h D.hh D.profile D.multiplicity
  let t := amplitudeProfileScalar h D.hh D.profile regularBase
  have hsource := multiplicityValue_eq_profile_product Q
    D.level D.torsion D.multiplicity h D.hh
    D.profile D.phase D.profile_factor input
  have htarget := amplitudeWithLevel_value_eq_profile_product Q
    D.level D.torsion regularBase h D.hh
    D.profile D.phase D.profile_factor input
  dsimp only [CanonicalAmplitudeLiftData.presentation,
    CanonicalAmplitudeLiftData.regularizedPresentation]
  rw [amplitudeMultiplicityPresentation_value,
    amplitudeWithLevelPresentation_value, hsource, htarget]
  by_cases ht : degreeScalarProduct Q t input = 0
  · change degreeScalarProduct (twinQuotientPresentation P)
        (amplitudeProfileScalar h D.hh D.profile regularBase)
          input = 0 at ht
    have hs : degreeScalarProduct Q s input = 0 :=
      degreeScalarProduct_zero_of Q s t
        (fun degree hz =>
          D.multiplicityScalar_zero_of_regular_zero P
            regularBase hregular degree hz) input ht
    simp [Q, s, ht, hs]
  · change degreeScalarProduct (twinQuotientPresentation P)
        (amplitudeProfileScalar h D.hh D.profile regularBase)
          input ≠ 0 at ht
    simp only [ite_eq_right ht]
    field_simp
    ring

/-- Physical one-query reduction from the lift to the regularized
matrix at the supplied base. -/
def CanonicalAmplitudeLiftData.toRegularizedFiniteQuery
    (regularBase : Fin n → P.field.K)
    (hregular : D.RegularBase P regularBase) :
    StructuredFiniteQuery publicInputBits.toFinEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value (D.presentation P))
      (value (D.regularizedPresentation P regularBase)) := by
  let Q := twinQuotientPresentation P
  let s : PlaneGraphInput → P.field.K :=
    degreeScalarProduct Q
      (multiplicityProfileScalar h D.hh D.profile D.multiplicity)
  let t : PlaneGraphInput → P.field.K :=
    degreeScalarProduct Q
      (amplitudeProfileScalar h D.hh D.profile regularBase)
  have hs : FP publicInputBits
      (numberFieldEncoding P.field.planarHomBasis) s :=
    multiplicityProfileScalar_product_publicFP Q
      h D.hh D.profile D.multiplicity
  have ht : FP publicInputBits
      (numberFieldEncoding P.field.planarHomBasis) t :=
    amplitudeProfileScalar_product_publicFP Q
      h D.hh D.profile regularBase
  exact zeroAwareScalarStructuredFiniteQuery P.field
    s t hs ht
    (value (D.presentation P))
    (value (D.regularizedPresentation P regularBase))
    (D.value_recover_from_regularized P regularBase hregular)

/-- Lift hardness transfers to the regularized public matrix. -/
theorem CanonicalAmplitudeLiftData.regularized_hardness_transfer
    (regularBase : Fin n → P.field.K)
    (hregular : D.RegularBase P regularBase)
    (hard : IsTuringHard (D.presentation P)) :
    IsTuringHard (D.regularizedPresentation P regularBase) := by
  have hfamily :=
    (isTuringHard_iff_structuredGHAdaptive (D.presentation P)).mp hard
  apply (isTuringHard_iff_structuredGHAdaptive
    (D.regularizedPresentation P regularBase)).mpr
  intro problem
  obtain ⟨outer⟩ := hfamily problem
  exact ⟨outer.compOfOracleOutputSize
    (D.toRegularizedFiniteQuery P regularBase hregular)
    ([] : List Bool)
    (ghFieldValue_polynomialOutputSize
      (D.regularizedPresentation P regularBase))⟩

end SymPlGH.GHStatement
