module

public import SymPlGH.Problem.Matching.MatchingVertexOrbit

/-!
# Odd-face orientation for every matching graph component

An exact-one edge selection covers each vertex of the actual matching
graph exactly once. Componentwise Euler parity and the face-incidence
solver therefore construct one row-indexed orientation whose face
count is odd on every component. The alternative branch, with no
exact-one selection, has zero Holant value. These existence statements
do not require planarity; the later Pfaffian sign theorem will.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section

/-- Any valid matching edge selection gives an odd-face orientation on
every generated component of its row/flag graph rotation system. -/
theorem matching_exists_oddFaceOrientation_allComponents
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (selection : Fin code.right.length → Fin 2)
    (hleft : LeftOneHot code
      (selectionAssignment degrees weights code hcode selection)) :
    ∃ flip : Fin code.right.length → ZMod 2,
      ∀ face : FaceOrbit (rowGraphSystem degrees weights code hcode),
        orientedFaceParity (rowGraphSystem degrees weights code hcode)
          flip face = 1 := by
  apply exists_oddFaceOrientation_of_oneHotFlags
    (rowGraphSystem degrees weights code hcode)
    (rowGraphSystem_pairing_flag degrees weights code hcode)
    (fun row => selection row = 1)
  exact matching_rowVertexOneHotFlags
    degrees weights code hcode selection hleft

end
end SymPlGH.Problem.Matching
