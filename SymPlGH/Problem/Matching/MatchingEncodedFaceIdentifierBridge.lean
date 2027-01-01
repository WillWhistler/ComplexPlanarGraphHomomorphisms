module

public import SymPlGH.Algorithm.Pfaffian.NumericMapFaceRepresentativeProgram
public import SymPlGH.Problem.Matching.MatchingNumericFaceBridge

/-!
# Encoded face identifiers for matching graph rows

The certified numeric map-table program returns the same face numbers as
the source and target faces used by the matching odd-face equations. This
bridge starts from the numbered graph map's rotation and pairing tables;
building those tables directly from the raw Holant row encoding remains a
separate machine construction.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian

variable {K : Type} [CommSemiring K]
variable (degrees : List ℕ) (weights : List K) (code : RawCode)
variable (hcode : code.WellFormed (palette degrees weights))

/-- The encoded map-table program returns the numeric source face of a
matching edge row. -/
theorem encoded_matching_source_face
    (row : Fin code.right.length) :
    numericMapFaceIdentifierProgram.run
        ((numericSuccessorTable
            (graphMap degrees weights code hcode).rotation,
          numericSuccessorTable
            (graphMap degrees weights code hcode).pairing),
          (finProdFinEquiv (row, (0 : Fin 2))).val) =
      (matchingNumericFaceSource
        degrees weights code hcode row).val.val := by
  exact (numericMapFaceIdentifierProgram_mapFaceId
    (graphMap degrees weights code hcode)
    (finProdFinEquiv (row, (0 : Fin 2)))).trans rfl

/-- The encoded map-table program returns the numeric target face of a
matching edge row. -/
theorem encoded_matching_target_face
    (row : Fin code.right.length) :
    numericMapFaceIdentifierProgram.run
        ((numericSuccessorTable
            (graphMap degrees weights code hcode).rotation,
          numericSuccessorTable
            (graphMap degrees weights code hcode).pairing),
          (finProdFinEquiv (row, (1 : Fin 2))).val) =
      (matchingNumericFaceTarget
        degrees weights code hcode row).val.val := by
  exact (numericMapFaceIdentifierProgram_mapFaceId
    (graphMap degrees weights code hcode)
    (finProdFinEquiv (row, (1 : Fin 2)))).trans rfl

/-- The encoded representative list covers every numeric face used by
the finite matching odd-face solver. -/
theorem encodedMatchingFaceRepresentatives_complete
    (face : NumericFace (graphMap degrees weights code hcode)) :
    face.val.val ∈
      numericMapFaceRepresentativeProgram.run
        (numericSuccessorTable
          (graphMap degrees weights code hcode).rotation,
          numericSuccessorTable
          (graphMap degrees weights code hcode).pairing) :=
  numericFace_mem_representatives
    (graphMap degrees weights code hcode) face

end SymPlGH.Problem.Matching
