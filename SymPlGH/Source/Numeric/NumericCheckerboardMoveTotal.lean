module

public import SymPlGH.Source.Permutation.PermutationCheckerboardMoveExists
public import SymPlGH.Source.Numeric.NumericCheckerboardMoveCorrect
public import SymPlGH.Source.Map.MapInvariantComponentPlanarity

/-!
# Total rooted selector on the actual map tables

On a connected plane checkerboard map the numeric scan returns an
eligible move with its original numbered dart.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

open SymPlGH.Algorithm.Pfaffian

/-- Read a checkerboard on the proof-side permutations directly
from the two bit assignments on the numbered map rows. -/
def checkerboardColouringOfBits (code : MapCode) (well : code.WellFormed)
    (shore colour : Fin code.dartCount → Bool)
    (shoreAtVertex : ∀ d, shore (code.rotation d) = shore d)
    (shoreAcrossEdge : ∀ d, shore (code.pairing d) = !(shore d))
    (colourAtFace : ∀ d, colour (code.faceRotation d) = colour d)
    (colourAcrossEdge : ∀ d, colour (code.pairing d) ≠ colour d) :
    (code.componentPermutationSystem well).CheckerboardColouring where
  shore := shore
  faceColour := colour
  pairInvolutive := well.2.1
  shoreAtVertex := shoreAtVertex
  shoreAcrossEdge := shoreAcrossEdge
  colourAtFace := colourAtFace
  colourAcrossEdge d := Bool.eq_not_of_ne (colourAcrossEdge d)

/-- On a checkerboard-coloured plane map with an edge, the move selector finds a move. -/
theorem numericCheckerboardMoveSelector_total (code : MapCode)
    (plane : code.IsPlane)
    (colour : (code.componentPermutationSystem plane.1).CheckerboardColouring)
    (root : Fin code.dartCount) :
    ∃ (kind : Fin 3) (dart : ℕ) (bound : dart < code.dartCount),
      numericCheckerboardMoveSelectorProgram.run
          ((numericSuccessorTable code.rotation, numericSuccessorTable code.pairing), root.val) =
        some (kind, dart) ∧
      (code.componentPermutationSystem plane.1).EligibleCheckerboardMove root ⟨dart, bound⟩ kind := by
  have planar := (code.isPlanar_iff_isPlane_of_connected plane.2.2.1 plane.2.1).mpr plane
  have one : (code.componentPermutationSystem plane.1).componentCount = 1 :=
    (code.componentPermutationSystem_componentCount plane.1).trans
      (code.componentCount_eq_one_of_connected plane.2.2.1 plane.2.1)
  have existsMove := (code.componentPermutationSystem plane.1).exists_checkerboardMove colour root one
    (code.componentPermutationSystem_planarEulerMeasure_zero plane.1 planar)
  cases found : numericCheckerboardMoveSelectorProgram.run
      ((numericSuccessorTable code.rotation, numericSuccessorTable code.pairing), root.val) with
  | none =>
    exact False.elim ((code.numericCheckerboardMoveSelector_none_iff plane.1 root).mp found existsMove)
  | some entry =>
    obtain ⟨bound, eligible⟩ := code.numericCheckerboardMoveSelector_some plane.1 root found
    exact ⟨entry.1, entry.2, bound, rfl, eligible⟩

end SymPlGH.Source.MapCode
