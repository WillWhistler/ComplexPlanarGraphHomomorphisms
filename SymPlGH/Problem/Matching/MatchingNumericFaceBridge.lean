module

public import SymPlGH.Algorithm.Pfaffian.FiniteFaceIdentifiers
public import SymPlGH.Problem.Matching.MatchingFaceParity

/-!
# Numbered face identifiers for matching Holant graphs

The matching graph map numbers the flags of right edge row `i` as
`(i, 0)` and `(i, 1)`. Its executable face identifiers are the least
numbered darts in the face-rotation cycles. This module transports
those identifiers to the face-orbit quotient of `rowGraphSystem`.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Bridge
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

noncomputable section

/-- Face rotation of the numbered graph map intertwines the
row/flag face permutation via the standard product numbering. -/
theorem graphMap_faceRotation_rowFlag
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (position : Fin code.right.length × Fin 2) :
    finProdFinEquiv
      (((rowGraphSystem degrees weights code hcode).left *
          (rowGraphSystem degrees weights code hcode).right)
        position) =
      (graphMap degrees weights code hcode).faceRotation
        (finProdFinEquiv position) := by
  let system := rowGraphSystem degrees weights code hcode
  let map := graphMap degrees weights code hcode
  have hleft (point : Fin code.right.length × Fin 2) :
      finProdFinEquiv (system.left point) =
        map.rotation (finProdFinEquiv point) := by
    simp [system, map, rowGraphSystem, graphMap,
      graphDartFinEquiv, transportPerm]
  have hright (point : Fin code.right.length × Fin 2) :
      finProdFinEquiv (system.right point) =
        map.pairing (finProdFinEquiv point) := by
    rcases point with ⟨row, flag⟩
    simp [system, rowGraphSystem_pairing_flag,
      graphMap_pairing_flag, map]
  change finProdFinEquiv (system.left (system.right position)) =
    map.rotation (map.pairing (finProdFinEquiv position))
  rw [hleft, hright]

/-- The canonical numeric faces of the matching graph are exactly its
mathematical row/flag face orbits. -/
noncomputable def matchingNumericFaceEquiv
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    NumericFace (graphMap degrees weights code hcode) ≃
      FaceOrbit (rowGraphSystem degrees weights code hcode) :=
  (numericFaceEquiv
    (graphMap degrees weights code hcode)
    (graphMap_wellFormed degrees weights code hcode)).trans
    ((Quotient.congr finProdFinEquiv
      (fun first last =>
        sameCycle_congr finProdFinEquiv
          (fun point => by
            exact graphMap_faceRotation_rowFlag degrees weights
              code hcode point) first last)).symm)

/-- The numeric face identifier of a numbered row flag denotes the
same face orbit as that row flag in `rowGraphSystem`. -/
theorem matchingNumericFaceEquiv_of_rowFlag
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (position : Fin code.right.length × Fin 2) :
    matchingNumericFaceEquiv degrees weights code hcode
      (numericFaceOfDart
        (graphMap degrees weights code hcode)
        (graphMap_wellFormed degrees weights code hcode)
        (finProdFinEquiv position)) =
      (⟦position⟧ : FaceOrbit
        (rowGraphSystem degrees weights code hcode)) := by
  let map := graphMap degrees weights code hcode
  let hmap := graphMap_wellFormed degrees weights code hcode
  let system := rowGraphSystem degrees weights code hcode
  let rowToMap : FaceOrbit system ≃
      FaceOrbit (map.componentPermutationSystem hmap) :=
    Quotient.congr finProdFinEquiv
      (fun first last =>
        sameCycle_congr finProdFinEquiv
          (fun point =>
            graphMap_faceRotation_rowFlag degrees weights
              code hcode point) first last)
  have hnumeric : numericFaceEquiv map hmap
      (numericFaceOfDart map hmap (finProdFinEquiv position)) =
        (⟦finProdFinEquiv position⟧ :
          FaceOrbit (map.componentPermutationSystem hmap)) :=
    numericFaceEquiv_numericFaceOfDart map hmap _
  change rowToMap.symm
      (numericFaceEquiv map hmap
        (numericFaceOfDart map hmap
          (finProdFinEquiv position))) = ⟦position⟧
  apply rowToMap.injective
  rw [rowToMap.apply_symm_apply, hnumeric]
  rfl

/-- Numeric face at flag zero of an edge row. -/
def matchingNumericFaceSource
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) :
    NumericFace (graphMap degrees weights code hcode) :=
  numericFaceOfDart
    (graphMap degrees weights code hcode)
    (graphMap_wellFormed degrees weights code hcode)
    (finProdFinEquiv (row, 0))

/-- Numeric face at flag one of an edge row. -/
def matchingNumericFaceTarget
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) :
    NumericFace (graphMap degrees weights code hcode) :=
  numericFaceOfDart
    (graphMap degrees weights code hcode)
    (graphMap_wellFormed degrees weights code hcode)
    (finProdFinEquiv (row, 1))

/-- Numeric source faces correspond to the row/flag source orbits. -/
theorem matchingNumericFaceSource_bridge
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) :
    matchingNumericFaceEquiv degrees weights code hcode
      (matchingNumericFaceSource degrees weights code hcode row) =
        rowFaceSource (rowGraphSystem degrees weights code hcode)
          row := by
  exact matchingNumericFaceEquiv_of_rowFlag degrees weights
    code hcode (row, 0)

/-- Numeric target faces correspond to the row/flag target orbits. -/
theorem matchingNumericFaceTarget_bridge
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) :
    matchingNumericFaceEquiv degrees weights code hcode
      (matchingNumericFaceTarget degrees weights code hcode row) =
        rowFaceTarget (rowGraphSystem degrees weights code hcode)
          row := by
  calc
    _ = (⟦(row, 1)⟧ : FaceOrbit
        (rowGraphSystem degrees weights code hcode)) :=
      matchingNumericFaceEquiv_of_rowFlag degrees weights
        code hcode (row, 1)
    _ = rowFaceTarget (rowGraphSystem degrees weights code hcode)
        row := by
      change (⟦(row, 1)⟧ : FaceOrbit
        (rowGraphSystem degrees weights code hcode)) =
          ⟦(rowGraphSystem degrees weights code hcode).right
            (row, 0)⟧
      rw [rowGraphSystem_pairing_flag]
      rfl

/-- Numeric source equality is equivalent to equality of its
mathematical face orbit. -/
theorem matchingNumericFaceSource_eq_iff
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length)
    (face : NumericFace (graphMap degrees weights code hcode)) :
    matchingNumericFaceSource degrees weights code hcode row = face ↔
      rowFaceSource (rowGraphSystem degrees weights code hcode) row =
        matchingNumericFaceEquiv degrees weights code hcode face := by
  constructor
  · intro heq
    rw [← heq, matchingNumericFaceSource_bridge]
  · intro heq
    apply (matchingNumericFaceEquiv degrees weights code hcode).injective
    rwa [matchingNumericFaceSource_bridge]

/-- Numeric target equality is equivalent to equality of its
mathematical face orbit. -/
theorem matchingNumericFaceTarget_eq_iff
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length)
    (face : NumericFace (graphMap degrees weights code hcode)) :
    matchingNumericFaceTarget degrees weights code hcode row = face ↔
      rowFaceTarget (rowGraphSystem degrees weights code hcode) row =
        matchingNumericFaceEquiv degrees weights code hcode face := by
  constructor
  · intro heq
    rw [← heq, matchingNumericFaceTarget_bridge]
  · intro heq
    apply (matchingNumericFaceEquiv degrees weights code hcode).injective
    rwa [matchingNumericFaceTarget_bridge]

end
end SymPlGH.Problem.Matching
