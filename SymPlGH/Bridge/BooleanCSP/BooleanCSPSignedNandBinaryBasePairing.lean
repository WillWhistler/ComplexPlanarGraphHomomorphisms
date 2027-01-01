module

public import SymPlGH.Bridge.BinaryLRComputedSourcePlanarity
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandCandidatePairing

/-!
# Exact crossing table of the LR binary incidence base

The computed binary subdivision is planar independently of the unary
printer. Its physical edge numbering flips the even and odd darts of
each CSP scope port, which is the precise base premise required by the
checked unary-leaf pairing comparison.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open PlanarHom.Complexity

private theorem toMapCode_pairing_edgeFlipTable
    (raw : RawCode) (rotation : Equiv.Perm (Dart raw)) :
    (markerMapNumericTables (toMapCode raw rotation)).2 =
      edgeFlipTable raw.edgeCount := by
  unfold markerMapNumericTables edgeFlipTable
  change (List.ofFn fun dart : Fin (raw.edgeCount * 2) =>
      ((toMapCode raw rotation).pairing dart).val) =
        (List.range raw.edgeCount).flatMap
          (fun edge => [2 * edge + 1, 2 * edge])
  rw [List.ofFn_mul]
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.flatMap_map, List.ofFn_eq_map]
  change
    ((List.finRange raw.edgeCount).map
      (fun i => List.ofFn (fun j : Fin 2 =>
        ((toMapCode raw rotation).pairing
          ⟨i.val * 2 + j.val, by
            change i.val * 2 + j.val < raw.edgeCount * 2
            omega⟩).val))).flatten =
      ((List.finRange raw.edgeCount).map
        (fun edge => [2 * edge.val + 1, 2 * edge.val])).flatten
  congr 1
  apply List.map_congr_left
  intro edge hmem
  change List.ofFn (fun side : Fin 2 =>
      ((toMapCode raw rotation).pairing
        ⟨edge.val * 2 + side.val, by
          change edge.val * 2 + side.val < raw.edgeCount * 2
          omega⟩).val) =
    [2 * edge.val + 1, 2 * edge.val]
  simp only [List.ofFn_succ, List.ofFn_zero,
    List.cons.injEq, and_true]
  constructor
  · have hdart :
        (⟨edge.val * 2, by omega⟩ :
          Fin (raw.edgeCount * 2)) =
          dartEquiv raw (edge, false) := by
      apply Fin.ext
      simp [dartEquiv_rank, dartRank, Nat.mul_comm]
    change ((toMapCode raw rotation).pairing
      (⟨edge.val * 2, by omega⟩ :
        Fin (raw.edgeCount * 2))).val = 2 * edge.val + 1
    rw [hdart, toMapCode_pairing_dart]
    simp [flipDart, dartEquiv_rank, dartRank]
  · have hdart :
        (⟨edge.val * 2 + 1, by omega⟩ :
          Fin (raw.edgeCount * 2)) =
          dartEquiv raw (edge, true) := by
      apply Fin.ext
      simp [dartEquiv_rank, dartRank, Nat.mul_comm]
    change ((toMapCode raw rotation).pairing
      (⟨edge.val * 2 + 1, by omega⟩ :
        Fin (raw.edgeCount * 2))).val = 2 * edge.val
    rw [hdart, toMapCode_pairing_dart]
    simp [flipDart, dartEquiv_rank, dartRank]

/-- The physical binary LR base has exactly the edge-flip table on
the first `2*|E|` CSP scope IDs. -/
theorem binaryLRComputedIncidenceMap_pairing_edgeFlip
    (g : MixedCode) (hg : g.Valid 1 1) :
    (markerMapNumericTables
      (binaryLRComputedIncidenceMap g hg)).2 =
      edgeFlipTable (2 * g.edges.length) := by
  let source := binaryLRSourceMap g hg
  change (markerMapNumericTables
    (binaryLRSubdivisionNumericMap source
      (binaryLRSourceMap_wellFormed g hg))).2 = _
  change (markerMapNumericTables
    (toMapCode (binaryLRSubdivisionCarrier source)
      (binaryLRSubdivisionRotation source
        (binaryLRSourceMap_wellFormed g hg)))).2 = _
  rw [toMapCode_pairing_edgeFlipTable]
  simp [binaryLRSubdivisionCarrier, source]

/-- The printed final code and the actual planar LR-plus-unary
schedule agree on every crossing and have identical dart counts. -/
theorem caiFuSignedNandCandidateMap_pairing_eq_binarySchedule
    (input : CaiFuSignedNandPlanarSource) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).2 =
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length
          (binaryLRComputedIncidenceMap
            input.val input.property.1))).2 :=
  caiFuSignedNandCandidateMap_pairing_eq_schedule
    input (binaryLRComputedIncidenceMap
      input.val input.property.1)
    (binaryLRComputedIncidenceMap_dartCount
      input.val input.property.1)
    (binaryLRComputedIncidenceMap_pairing_edgeFlip
      input.val input.property.1)

/-- The dart count of the signed NAND candidate map follows the binary schedule. -/
theorem caiFuSignedNandCandidateMap_dartCount_eq_binarySchedule
    (input : CaiFuSignedNandPlanarSource) :
    (caiFuSignedNandCandidateMap input).dartCount =
    ((caiFuSignedNandUnaryLeafSchedule
      input.val input.property.1).build
        input.val.unaries.length
        (binaryLRComputedIncidenceMap
          input.val input.property.1)).dartCount :=
  caiFuSignedNandCandidateMap_dartCount_eq_schedule
    input (binaryLRComputedIncidenceMap
      input.val input.property.1)
    (binaryLRComputedIncidenceMap_dartCount
      input.val input.property.1)
    (binaryLRComputedIncidenceMap_pairing_edgeFlip
      input.val input.property.1)

end SymPlGH.Bridge
