module

public import SymPlGH.Bridge.PlaneNumericFaceEndpoints
public import SymPlGH.Bridge.PlaneFaceIncidenceSolver

/-!
# Numeric face identifiers of a raw bipartite map

The costed face endpoint machine uses the two numeric map tables. Its
semantic interface below records the exact table equality needed to
identify each printed number with a source face orbit. This makes the
source-to-numeric comparison explicit until the general row-port table
equivalence has been proved.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.Matching

/-- The physical numeric left port table has one entry per edge on a
unit-incidence raw code. -/
theorem numericRawPortTable_length
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1) :
    (numericPortTable code.toNumeric.2.1).length =
      code.edgeCount := by
  have hports := sidePorts_length_of_count_one
    code.left hleft
  change (numericPortTable (code.left.map Row.toNumeric)).length = _
  rw [numericPortTable_rawRows, List.length_map]
  have hsame : (rowPortCandidates code.left).length =
      (sidePorts code.left).length := by
    simp [rowPortCandidates, sidePorts,
      List.length_flatten, List.map_ofFn,
      Function.comp_def]
    simpa using congrArg List.sum
      (List.ofFn_getElem_eq_map code.left
        (fun row => row.ports.length))
  exact hsame.trans hports

/-- The printed pairs have exactly one entry per physical edge. -/
theorem rawCodeFaceEndpointPairs_length
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1) :
    (rawCodeFaceEndpointPairsProgram.run code).length =
      code.edgeCount := by
  rw [rawCodeFaceEndpointPairsProgram_run]
  simp [numericRawFaceEndpointPairs,
    numericRawPortTable_length code hleft]

/-- On a complete numbered map table, the returned endpoint pair is
the least numbered dart in each of the two incident face orbits. -/
theorem rawCodeFaceEndpointPairs_mapFaces
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (htables :
      (numericRawRotationTable code.toNumeric,
        numericRawPairingTable code.toNumeric) =
      (numericSuccessorTable
        (toMapCode code rotation).rotation,
       numericSuccessorTable
        (toMapCode code rotation).pairing)) :
    rawCodeFaceEndpointPairsProgram.run code =
      List.ofFn (fun edge : Fin code.edgeCount =>
        ((mapFaceId (toMapCode code rotation)
          (dartEquiv code (edge, false))).val,
         (mapFaceId (toMapCode code rotation)
          (dartEquiv code (edge, true))).val)) := by
  rw [rawCodeFaceEndpointPairsProgram_run]
  unfold numericRawFaceEndpointPairs
  rw [List.mapIdx_eq_ofFn]
  have hlength := numericRawPortTable_length code hleft
  rw [hlength]
  apply congrArg List.ofFn
  funext edge
  dsimp
  rw [htables]
  apply Prod.ext
  · simpa [dartEquiv_rank, dartRank,
      Nat.mul_comm] using
      (numericMapFaceIdentifierProgram_mapFaceId
        (toMapCode code rotation)
        (dartEquiv code (edge, false)))
  · simpa [dartEquiv_rank, dartRank,
      Nat.mul_comm] using
      (numericMapFaceIdentifierProgram_mapFaceId
        (toMapCode code rotation)
        (dartEquiv code (edge, true)))

end SymPlGH.Bridge
