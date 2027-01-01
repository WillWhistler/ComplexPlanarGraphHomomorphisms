module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRealCubicOrbitSelection
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicLoopBridge
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicParallelBridge
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWCubicFinisherLabels
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF1M2CircleFree
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWOrbitDiagonalQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRegularThreeDiagonalInterpolation
public import SymPlGH.Bridge.PresentationComplexEmbedding

/-!
# Paid diagonal interpolation for the real cubic invariants

The physical versions of Gadgets 4, 7 and 9 supply a projectively
separated starter. Each F₁M₂^j sample retains the original EQ₃
degree on the inserted left vertices.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

open SymPlGH.Statement
open KowalczykQuartic (Transfer OrbitConditions OrbitFinishers starter)

noncomputable section

variable (P : Presentation 2) (a b : P.K)

/-- Under the nondegeneracy conditions, some physical cubic transfer has a real orbit. -/
theorem some_physical_real_orbit
    (nonzero : a * b ≠ 0) (nonRankOne : a * b ≠ 1) (differentPowers : a ^ 3 ≠ b ^ 3)
    (negativeException : ¬ (a * b = -1 ∧ a ^ 3 + b ^ 3 = 0))
    (realProduct : (presentationComplexEmbedding P (a * b)).im = 0)
    (realSum : (presentationComplexEmbedding P (a ^ 3 + b ^ 3)).im = 0) :
    ∃ operation : Transfer a b 3, OrbitConditions operation.matrix (starter a b) := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  rcases some_real_orbit (presentationComplexEmbedding P) a b nonzero nonRankOne differentPowers
    negativeException realProduct realSum with first | seventh | ninth
  · exact ⟨fourthTransfer a b, first⟩
  · exact ⟨seventhTransfer P a b, seventh⟩
  · exact ⟨ninthTransfer P a b, ninth⟩

/-- The finishers of the real cubic orbit. -/
def cubicFinishers : OrbitFinishers a b 3 where
  matrix := guoWilliamsThreeFinisherFamily (guoWilliamsF1DegreeThree a b) (guoWilliamsM2 3 a b)
  boundary := guoWilliamsF1M2ThreeFinishedBoundary a b
  program := guoWilliamsF1M2ThreeFinisherProgram a b
  printExact := guoWilliamsF1M2ThreeFinisherProgram_exact a b
  value := guoWilliamsF1M2ThreeFinishedBoundary_value a b
  circles := guoWilliamsF1M2ThreeFinishedBoundary_circles a b
  usesLabels := by
    intro label right allowed copy gen used
    exact guoWilliamsF1M2ThreeFinishedBoundary_usesLabels a b (allowed := allowed) label right copy gen used

/-- The real case supplies a paid family and a certificate of all
the left labels in every physical query. -/
theorem exists_realPaidDiagonals
    (nonzero : a * b ≠ 0) (nonRankOne : a * b ≠ 1) (differentPowers : a ^ 3 ≠ b ^ 3)
    (negativeException : ¬ (a * b = -1 ∧ a ^ 3 + b ^ 3 = 0))
    (realProduct : (presentationComplexEmbedding P (a * b)).im = 0)
    (realSum : (presentationComplexEmbedding P (a ^ 3 + b ^ 3)).im = 0) :
    ∃ query : GuoWilliamsPaidDiagonalInterpolationFamily P a b,
      ∀ (accept : ℕ → Prop), accept 3 →
        ∀ (left : List (Statement.Signature P.K 2)) (u v : P.K),
          let target := (guoWilliamsGeneratorPresentation P a b).extend left []
          let source := guoWilliamsMarkedDiagonalPresentation target u v
          ∀ (input : PlaneInput source),
            (∀ row ∈ input.val.left, accept row.label) →
            ∀ output ∈ (query left u v).queries input,
              ∀ row ∈ output.val.left, accept row.label := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  obtain ⟨operation, orbit⟩ := some_physical_real_orbit P a b nonzero nonRankOne differentPowers
    negativeException realProduct realSum
  have normal : (guoWilliamsFinisherNormalMatrix (cubicFinishers P a b).matrix).det ≠ 0 :=
    guoWilliamsF1DegreeThree_normal_det_ne_zero a b nonzero nonRankOne differentPowers
  exact ⟨KowalczykQuartic.orbitFiniteQuery P a b (cubicFinishers P a b) operation orbit normal,
    KowalczykQuartic.orbitFiniteQuery_leftLabels P a b (cubicFinishers P a b) operation orbit normal⟩

end

end SymPlGH.Bridge.KowalczykCubic
