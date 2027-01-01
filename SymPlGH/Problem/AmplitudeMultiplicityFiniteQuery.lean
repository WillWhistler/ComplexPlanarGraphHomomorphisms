module

public import SymPlGH.Problem.AmplitudeMultiplicityCanonical
public import SymPlGH.Problem.AmplitudeMultiplicityScalarProgram
public import SymPlGH.Problem.ZeroAwareScalarFiniteQuery
public import SymPlGH.Problem.TruthTableAdaptiveEmbedding
public import SymPlGH.Problem.StructuredOracleOutputSize
public import SymPlGH.Reduction.StructuredAdaptiveGuardedBoundsDerived

/-!
# Costed public GH query for an amplitude multiplicity lift

A supplied canonical torsion/level factorization with a common periodic
profile and active-residue admissibility gives a physical one-query
reduction from the original GH matrix to its multiplicity lift. The
query reuses the official plane graph. Recovery computes the two
degree-scalar products and handles inactive residues before division.
The reduction is independent of an algorithm for finding the supplied
factorization or for making the lifted matrix an actual gadget.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Reduction.Exact
open SymPlGH.Complexity
open scoped Classical

/-- Fixed exact data for amplitude removal with a common profile
and an admissible multiplicity on the active residues. -/
structure CanonicalAmplitudeLiftData {q : ℕ}
    (P : Presentation q) (n h : ℕ) where
  hh : 0 < h
  level : ∀ c : Fin (Fintype.card (TwinClass P.interaction)),
    TwinFiber P.interaction c → Fin n
  torsion : ∀ c : Fin (Fintype.card (TwinClass P.interaction)),
    TwinFiber P.interaction c → P.field.K
  base : Fin n → P.field.K
  multiplicity : Fin n → ℕ
  torsion_ne_zero : ∀ c x, torsion c x ≠ 0
  profile : Fin h → Fin n → P.field.K
  phase : Fin (Fintype.card (TwinClass P.interaction)) →
    ℕ → P.field.K
  amplitude_factor : ∀ c x,
    twinFibreAmplitude P.interaction c x =
      torsion c x * base (level c x)
  profile_factor : ∀ c degree a,
    levelMomentCoefficient level torsion c degree a =
      phase c degree *
        profile ⟨degree % h, Nat.mod_lt _ hh⟩ a
  admissible : AdmissibleProfileMultiplicity profile multiplicity

variable {q n h : ℕ} (P : Presentation q)
  (D : CanonicalAmplitudeLiftData P n h)

/-- The canonical presentation of the amplitude multiplicity lift. -/
noncomputable abbrev CanonicalAmplitudeLiftData.presentation :=
  amplitudeMultiplicityCanonicalPresentation P
    D.level D.multiplicity D.torsion

/-- The amplitude lift has as many twin classes as the original presentation. -/
theorem CanonicalAmplitudeLiftData.twinClass_card :
    Fintype.card (TwinClass (D.presentation P).interaction) =
      Fintype.card (TwinClass P.interaction) := by
  let : CharZero P.field.K := algebraRat.charZero P.field.K
  let : ∀ c, Nonempty (TwinFiber P.interaction c) := twinFiber_nonempty P.interaction
  exact amplitudeMultiplicityPresentation_twinClass_card_of_fibres (twinQuotientPresentation P)
    D.level D.multiplicity D.torsion
    (multiplicityFibre_nonempty_of_admissible D.level D.torsion D.multiplicity
      h D.hh D.profile D.phase D.profile_factor D.admissible)
    D.torsion_ne_zero (twinQuotientPresentation_reduced P)

/-- Exact public value equation used by the physical recovery program. -/
theorem CanonicalAmplitudeLiftData.value_recovery
    (input : PlaneGraphInput) :
    value P input =
      if degreeScalarProduct (twinQuotientPresentation P)
          (multiplicityProfileScalar h D.hh D.profile D.multiplicity)
            input = 0 then 0
      else degreeScalarProduct (twinQuotientPresentation P)
          (amplitudeProfileScalar h D.hh D.profile D.base) input /
        degreeScalarProduct (twinQuotientPresentation P)
          (multiplicityProfileScalar h D.hh D.profile D.multiplicity)
            input *
        value (D.presentation P) input :=
  value_recover_from_amplitudeMultiplicity P
    D.level D.torsion D.base D.multiplicity D.amplitude_factor
    h D.hh D.profile D.phase D.profile_factor
    (fun degree ht =>
      amplitudeProfileScalar_zero_of_multiplicity_zero
        h D.hh D.profile D.multiplicity D.admissible
        D.base degree ht) input

/-- One source-paid public query from the original fixed GH matrix to
the repeated-colour matrix, with exact zero-aware recovery. -/
def CanonicalAmplitudeLiftData.toStructuredFiniteQuery :
    StructuredFiniteQuery publicInputBits.toFinEncoding
      publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (value P) (value (D.presentation P)) := by
  let Q := twinQuotientPresentation P
  let s : PlaneGraphInput → P.field.K :=
    degreeScalarProduct Q
      (amplitudeProfileScalar h D.hh D.profile D.base)
  let t : PlaneGraphInput → P.field.K :=
    degreeScalarProduct Q
      (multiplicityProfileScalar h D.hh D.profile D.multiplicity)
  have hs : FP publicInputBits
      (numberFieldEncoding P.field.planarHomBasis) s :=
    amplitudeProfileScalar_product_publicFP Q
      h D.hh D.profile D.base
  have ht : FP publicInputBits
      (numberFieldEncoding P.field.planarHomBasis) t :=
    multiplicityProfileScalar_product_publicFP Q
      h D.hh D.profile D.multiplicity
  exact zeroAwareScalarStructuredFiniteQuery P.field
    s t hs ht (value P) (value (D.presentation P))
    (D.value_recovery P)

/-- An evaluator for the lifted public GH matrix gives an evaluator
for the original matrix by the same exact zero-aware scalar recovery. -/
theorem CanonicalAmplitudeLiftData.algorithm_transfer
    (easy : HasPolynomialTimeAlgorithm (D.presentation P)) :
    HasPolynomialTimeAlgorithm P := by
  let Q := twinQuotientPresentation P
  let s : PlaneGraphInput → P.field.K :=
    degreeScalarProduct Q
      (amplitudeProfileScalar h D.hh D.profile D.base)
  let t : PlaneGraphInput → P.field.K :=
    degreeScalarProduct Q
      (multiplicityProfileScalar h D.hh D.profile D.multiplicity)
  have hs : FP publicInputBits
      (numberFieldEncoding P.field.planarHomBasis) s :=
    amplitudeProfileScalar_product_publicFP Q
      h D.hh D.profile D.base
  have ht : FP publicInputBits
      (numberFieldEncoding P.field.planarHomBasis) t :=
    multiplicityProfileScalar_product_publicFP Q
      h D.hh D.profile D.multiplicity
  have heasy : FP publicInputBits
      (numberFieldEncoding P.field.planarHomBasis)
      (value (D.presentation P)) :=
    fp_publicValue_of_algorithm (D.presentation P) easy
  have hsource := fp_zeroAwareScalarValue P.field
    s t (value P) (value (D.presentation P))
    hs ht (D.value_recovery P) heasy
  exact hasPolynomialTimeAlgorithm_of_fp_publicValue P hsource

end SymPlGH.GHStatement
