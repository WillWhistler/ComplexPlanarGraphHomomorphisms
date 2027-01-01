module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWOrbitDiagonalQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourFixedDegreeHardness
public import SymPlGH.Bridge.PresentationComplexEmbedding

/-!
# Fixed-degree hardness for the nonzero real quartic case

The physical orbit and its numeric columns share an exact recurrence.
The F₃M₂^j finishers and degree-four cover only query diagrams
over the original generator and EQ₄.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykQuartic

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Matrix

noncomputable section

variable (P : Presentation 2) (a b : P.K)

def quarticFinishers : OrbitFinishers a b 4 where
  matrix := guoWilliamsThreeFinisherFamily guoWilliamsF3DegreeFour (guoWilliamsM2 4 a b)
  boundary := guoWilliamsF3M2FinishedBoundary a b
  program := guoWilliamsF3M2FinisherProgram a b
  printExact := guoWilliamsF3M2FinisherProgram_exact a b
  value := guoWilliamsF3M2FinishedBoundary_value a b
  circles := guoWilliamsF3M2FinishedBoundary_circles a b
  usesLabels := guoWilliamsF3M2FinishedBoundary_usesLabels a b

/-- The two paid orbit programs give an exact diagonal interpolation
family while preserving the equality-degree promise. -/
def orbitDiagonalInterpolation (operation : Transfer a b)
    (orbit : OrbitConditions operation.matrix (starter a b))
    (normals : (guoWilliamsFinisherNormalMatrix (quarticFinishers P a b).matrix).det ≠ 0) :
    GuoWilliamsDegreeFourDiagonalInterpolation P a b where
  query := orbitFiniteQuery P a b (quarticFinishers P a b) operation orbit normals
  leftLabels := orbitFiniteQuery_leftLabels P a b (quarticFinishers P a b) operation orbit normals

end

end KowalczykQuartic

open SymPlGH.Statement

/-- All nonzero real-product and real-quartic-sum hard parameters of
the quartic case have an exact EQ₄-only oracle reduction. -/
theorem guoWilliamsFourReal_fixedDegreeHard_of_product_ne_zero
    (P : Presentation 2) (a b : P.K)
    (nonzero : a * b ≠ 0) (nonRankOne : a * b ≠ 1) (differentPowers : a ^ 4 ≠ b ^ 4)
    (negativeException : ¬ (a * b = -1 ∧ a ^ 4 + b ^ 4 = 0))
    (realProduct : (presentationComplexEmbedding P (a * b)).im = 0)
    (realSum : (presentationComplexEmbedding P (a ^ 4 + b ^ 4)).im = 0) :
    CaiFuGWBinaryPlaneFixedDegreeModelEncodedHard
      (caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)) 4 := by
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  obtain ⟨operation, orbit⟩ := KowalczykQuartic.some_physical_real_orbit P
    (presentationComplexEmbedding P) a b nonzero nonRankOne differentPowers negativeException realProduct realSum
  let interpolation := KowalczykQuartic.orbitDiagonalInterpolation P a b operation orbit
    (guoWilliamsF3DegreeFour_normal_det_ne_zero a b nonzero nonRankOne differentPowers)
  by_cases negative : a * b = -1
  · exact guoWilliamsNegativeOneFour_fixedDegreeHard_of_diagonalInterpolation P a b negative interpolation
  · exact guoWilliamsRegularFour_fixedDegreeHard_of_diagonalInterpolation P a b
      (left_ne_zero_of_mul nonzero) (right_ne_zero_of_mul nonzero) nonRankOne negative interpolation

end SymPlGH.Bridge
