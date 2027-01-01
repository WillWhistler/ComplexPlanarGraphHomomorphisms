module

public import SymPlGH.Problem.Matching.MatchingPlanarity
public import SymPlGH.Algorithm.Pfaffian.FaceRowParity

/-!
# Face parity indexed by matching Holant edge rows

The graph extracted from a matching Holant code has one right-side row
per weighted edge and exactly two left-port darts per row. Transporting
its rotation through that row/flag equivalence gives the input expected
by the row-indexed face parity theorem.

This establishes the finite indexing bridge for connected graph maps.
The all-component Kasteleyn target and its polynomial-time construction
remain separate.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section

/-- The underlying graph rotation, numbered by weighted edge row and
one of its two incidence flags. -/
def rowGraphSystem
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    PermutationSystem (Fin code.right.length × Fin 2) where
  left :=
    ((leftPortFlagEquiv degrees weights code hcode).symm.trans
      (graphRotationSystem degrees weights code hcode).left).trans
        (leftPortFlagEquiv degrees weights code hcode)
  right := edgeFlagFlip code

/-- The right permutation of the row graph system swaps the two flags of each row. -/
@[simp] theorem rowGraphSystem_pairing_flag
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) (flag : Fin 2) :
    (rowGraphSystem degrees weights code hcode).right (row, flag) =
      (row, Equiv.swap 0 1 flag) :=
  rfl

/-- The row/flag graph is a simultaneous relabelling of the graph
rotation on left ports. -/
def rowGraphSystemIsomorphism
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    PermutationSystem.Isomorphism
      (graphRotationSystem degrees weights code hcode)
      (rowGraphSystem degrees weights code hcode) where
  pointEquiv := leftPortFlagEquiv degrees weights code hcode
  left_commutes := by
    intro position
    simp [rowGraphSystem]
  right_commutes := by
    intro position
    let equiv := leftPortFlagEquiv degrees weights code hcode
    obtain ⟨⟨row, flag⟩, rfl⟩ := equiv.symm.surjective position
    simpa [equiv, rowGraphSystem, graphRotationSystem] using
      graphEdgePairing_flag degrees weights code hcode row flag

end
end SymPlGH.Problem.Matching
