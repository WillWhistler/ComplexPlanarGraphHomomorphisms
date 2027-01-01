module

public import SymPlGH.Problem.Matching.MatchingFaceParity
public import SymPlGH.Problem.Matching.MatchingPartitionBridge
public import SymPlGH.Problem.Matching.MatchingPlanarity
public import SymPlGH.Algorithm.Pfaffian.OddFaceOrientation

/-!
# Odd-face orientation of a connected planar matching graph

The row/flag face count equals the certified graph map's face count.
Euler's equation then makes the odd-face target compatible whenever
the graph has an even number of active vertices. The resulting flip is
indexed by the weighted-edge rows of the original matching Holant code.

The theorem does not prove that odd face parity makes every perfect
matching have the same Pfaffian sign, nor does it cover disconnected
graph maps or certify a polynomial-time orientation algorithm.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section

/-- The face-orbit quotient of the row/flag presentation has exactly
the face count of the numbered graph map extracted from the code. -/
theorem rowGraphSystem_faceCount
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    Fintype.card (FaceOrbit (rowGraphSystem degrees weights code hcode)) =
      (graphMap degrees weights code hcode).faceCount := by
  let port := graphRotationSystem degrees weights code hcode
  let rows := rowGraphSystem degrees weights code hcode
  let iso := rowGraphSystemIsomorphism degrees weights code hcode
  have hface (position : RowPort code.left) :
      iso.pointEquiv ((port.left * port.right) position) =
        (rows.left * rows.right) (iso.pointEquiv position) := by
    simp only [Equiv.Perm.mul_apply]
    rw [iso.left_commutes, iso.right_commutes]
  have hcount := orbitCount_conj_equiv iso.pointEquiv hface
  calc
    Fintype.card (FaceOrbit rows) =
        Nat.card (FaceOrbit rows) := Nat.card_eq_fintype_card.symm
    _ = Permutation.orbitCount (rows.left * rows.right) :=
      card_orbitQuotient _
    _ = Permutation.orbitCount (port.left * port.right) :=
      hcount.symm
    _ = (graphMap degrees weights code hcode).faceCount :=
      (graphMap_faceCount degrees weights code hcode).symm

end
end SymPlGH.Problem.Matching
