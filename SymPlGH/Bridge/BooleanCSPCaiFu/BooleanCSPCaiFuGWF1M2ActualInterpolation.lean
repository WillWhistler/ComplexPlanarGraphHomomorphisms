module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF1M2PaidFinisher
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGWF2M1ActualInterpolation

/-!
# Paid degree-three F₁/M₂ marked-diagonal interpolation

The three actual degree-three words provide the original-palette
diagonal query whenever the recursive right starter has a nonscalar
orbit. The determinant follows from the printed F₁/M₂ formula.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Matrix

noncomputable section

/-- Exact three-choice degree-three query, retaining the starter
matrix hypotheses visibly at the caller. -/
def guoWilliamsF1M2ThreeActualInterpolation
    (P : Presentation 2) (a b : P.K)
    (starter : Program (List Unit)
      (PaletteLabelledOpenBoundary (guoWilliamsF2Palette a b)
        (fun _ : Fin 2 => false))
      (listBitEncoding unitBitEncoding)
      (paletteLabelledOpenBoundaryEncoding (guoWilliamsF2Palette a b)
        (fun _ : Fin 2 => false)))
    (boundary : ℕ → PaletteFormalBoundary (guoWilliamsF2Palette a b)
      (fun _ : Fin 2 => false))
    (starterCode : ∀ i, starter.run (List.replicate i ()) =
      PaletteLabelledOpenBoundary.ofBoundary (boundary i))
    (starterCircleFree : ∀ i, (boundary i).gadget.shape.circles = 0)
    (left : List (Statement.Signature P.K 2)) (u v : P.K)
    (A B : Matrix (Fin 2) (Fin 2) P.K)
    (symmetricA : A.IsSymm) (symmetricB : B.IsSymm)
    (starterUnit : IsUnit A) (transitionUnit : IsUnit (A * B))
    (nonScalar : ∀ k : ℕ, 0 < k → ∀ c : P.K,
      (A * B) ^ k ≠ c • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (starterTable : ∀ i x y, (boundary i).sourceValue ![x,y] =
      ((A * B) ^ i * A) x y)
    (hX : a * b ≠ 0) (hXone : a * b ≠ 1)
    (hpower : a ^ 3 ≠ b ^ 3) :
    let target := (guoWilliamsGeneratorPresentation P a b).extend left []
    let source := guoWilliamsMarkedDiagonalPresentation target u v
    StructuredFiniteQuery (planeInputBitEncoding source) (planeInputBitEncoding target)
      (valueBitEncoding target) (valueBitEncoding target)
      (planarHolantTarget source) (planarHolantTarget target) := by
  letI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  exact guoWilliamsThreeChoiceActualInterpolation P a b
    (guoWilliamsF1DegreeThree a b) (guoWilliamsM2 3 a b)
    (guoWilliamsF1M2ThreeFinishedBoundary a b)
    (guoWilliamsF1M2ThreeFinisherProgram a b)
    (guoWilliamsF1M2ThreeFinisherProgram_exact a b)
    (guoWilliamsF1M2ThreeFinishedBoundary_circles a b)
    (guoWilliamsF1M2ThreeFinishedBoundary_value a b)
    starter boundary starterCode starterCircleFree left u v A B
    symmetricA symmetricB starterUnit transitionUnit nonScalar starterTable
    (guoWilliamsF1DegreeThree_normal_det_ne_zero a b hX hXone hpower)

end

end SymPlGH.Bridge
