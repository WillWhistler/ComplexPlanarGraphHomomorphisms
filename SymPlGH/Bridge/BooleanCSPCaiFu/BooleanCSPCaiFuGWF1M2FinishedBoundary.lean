module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF1M2ThreeBoundaryAction

/-!
# The literal degree-three F₁/M₂ finishers

The physical F₁ cap is the F₂ degree-three pair, while each
M₂ block is the grouped degree-three planar operator. The port order
is inherited from their actual pair actions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Matrix

variable {K : Type} [Field K]

/-- The degree-three `F2` signature is the degree-three `F1` signature. -/
theorem guoWilliamsF2Three_eq_F1 (a b : K) :
    guoWilliamsF2 3 a b = guoWilliamsF1DegreeThree a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [guoWilliamsF2, guoWilliamsF1DegreeThree]

/-- The chosen F₁, F₁M₂, F₁M₂² boundary, with its exact physical
external order. -/
def guoWilliamsF1M2ThreeFinishedBoundary (a b : K) (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false)) :
    PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => true) :=
  guoWilliamsF2ThreeBoundaryAction a b
    (guoWilliamsM1BoundaryPower
      (guoWilliamsM2ThreeBoundaryAction a b) source label.val)

/-- For a symmetric binary source, the degree-three `F₁`/`M₂` finished boundary is the diagonal
    binary function whose two entries are the coordinates obtained by applying the chosen finisher
    matrix to the source's boundary coordinates. -/
theorem guoWilliamsF1M2ThreeFinishedBoundary_value (a b : K)
    (label : Fin 3)
    (source : PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false))
    (symmetric : ∀ u v : Fin 2,
      source.sourceValue ![u,v] = source.sourceValue ![v,u])
    (x y : Fin 2) :
    let coords := (guoWilliamsThreeFinisherFamily
      (guoWilliamsF1DegreeThree a b) (guoWilliamsM2 3 a b) label) *ᵥ
      guoWilliamsBoundaryCoordinates source
    (guoWilliamsF1M2ThreeFinishedBoundary a b label source).sourceValue ![x,y] =
      guoWilliamsDiagonal (coords 0) (coords 1) x y := by
  dsimp only
  let current := guoWilliamsM1BoundaryPower
    (guoWilliamsM2ThreeBoundaryAction a b) source label.val
  have hpower := guoWilliamsM1BoundaryPower_exact
    (guoWilliamsM2ThreeBoundaryAction a b) (guoWilliamsM2 3 a b)
    (guoWilliamsM2ThreeBoundaryAction_symmetric a b)
    (guoWilliamsM2ThreeBoundaryAction_coordinates a b)
    source symmetric label.val
  have matrices :
      guoWilliamsThreeFinisherFamily (guoWilliamsF1DegreeThree a b)
        (guoWilliamsM2 3 a b) label =
      guoWilliamsF1DegreeThree a b * (guoWilliamsM2 3 a b) ^ label.val := by
    fin_cases label
    · change _ = _ * _ ^ 0
      exact (Matrix.mul_one _).symm
    · change _ * _ = _ * _ ^ 1
      rw [pow_one]
    · change (_ * _) * _ = _ * _ ^ 2
      rw [pow_two]
      exact Matrix.mul_assoc _ _ _
  have hvec :
      (guoWilliamsThreeFinisherFamily (guoWilliamsF1DegreeThree a b)
        (guoWilliamsM2 3 a b) label) *ᵥ
          guoWilliamsBoundaryCoordinates source =
      (guoWilliamsF2 3 a b) *ᵥ guoWilliamsBoundaryCoordinates current := by
    rw [matrices, guoWilliamsF2Three_eq_F1]
    exact (Matrix.mulVec_mulVec (guoWilliamsBoundaryCoordinates source)
      (guoWilliamsF1DegreeThree a b)
      ((guoWilliamsM2 3 a b) ^ label.val)).symm.trans
      (congrArg (fun coords => (guoWilliamsF1DegreeThree a b) *ᵥ coords)
        hpower.2.symm)
  rw [guoWilliamsF1M2ThreeFinishedBoundary,
    guoWilliamsF2ThreeBoundaryAction_value]
  exact congrArg (fun coords =>
      guoWilliamsDiagonal (coords 0) (coords 1) x y) hvec.symm

end SymPlGH.Bridge
