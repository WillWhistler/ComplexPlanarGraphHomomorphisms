module

public import SymPlGH.Problem.Matching.MatchingGraphRotationTableProgram

/-!
# The numeric matching rotation table is the graph map rotation

The TM2 table producer follows an edge label to its unique left port,
advances that port in its row, and returns through the edge label to a
numbered graph dart. This module identifies that numeric calculation
with the dependent permutation used in `graphMap`.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Algorithm.Pfaffian

private theorem numeric_matching_right_edge
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) (flag : Fin 2) :
    (((code.right.map Row.toNumeric)[row.val]?.getD (0, [])).2[
      flag.val]?.getD 0) =
      (edgeAt code.right
        (rightFlagPortEquiv degrees weights code hcode
          (row, flag))).val := by
  have hlen := rightRow_arity_two degrees weights code hcode row
  have hflag : flag.val < (code.right.get row).ports.length := by
    rw [hlen]
    exact flag.isLt
  simp [Row.toNumeric, rightFlagPortEquiv,
    Equiv.sigmaEquivProdOfEquiv,
    Equiv.sigmaCongrRight, finCongr,
    edgeAt]
  have hflag' : flag.val < code.right[row.val].ports.length := by
    simpa only [List.get_eq_getElem] using hflag
  rw [List.getElem?_eq_getElem hflag']
  rfl

private theorem matching_left_port_eq
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) (flag : Fin 2) :
    (sidePortEquiv code.left hcode.2.2.1).symm
      (edgeAt code.right
        (rightFlagPortEquiv degrees weights code hcode
          (row, flag))) =
      (leftPortFlagEquiv degrees weights code hcode).symm
        (row, flag) := by
  rfl

private theorem numeric_matching_rotation_flag
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) (flag : Fin 2) :
    numericMatchingGraphRotationAt code.toNumeric
      (finProdFinEquiv (row, flag)).val =
      (finProdFinEquiv
        (leftPortFlagEquiv degrees weights code hcode
          (rotateRowPorts code.left
            ((leftPortFlagEquiv degrees weights code hcode).symm
              (row, flag))))).val := by
  let rightPosition :=
    rightFlagPortEquiv degrees weights code hcode (row, flag)
  let edge := edgeAt code.right rightPosition
  let leftPosition :=
    (sidePortEquiv code.left hcode.2.2.1).symm edge
  have hval :
      (finProdFinEquiv (row, flag)).val =
        flag.val + 2 * row.val := by
    rfl
  have hdiv : (finProdFinEquiv (row, flag)).val / 2 = row.val := by
    rw [hval]
    omega
  have hmod : (finProdFinEquiv (row, flag)).val % 2 = flag.val := by
    rw [hval]
    omega
  have hsource :
      (edgeAt code.left leftPosition).val = edge.val := by
    exact congrArg Fin.val
      ((sidePortEquiv code.left hcode.2.2.1).apply_symm_apply edge)
  have hlookup := numericPortLookup_rawRows
    code.left hcode.2.2.1 leftPosition
  rw [hsource] at hlookup
  have hnext := numericNextPortEdge_rawRows
    code.left leftPosition
  have hnextEdge :
      numericNextPortEdge (code.left.map Row.toNumeric)
        (edge.val, (leftPosition.1.val, leftPosition.2.val)) =
      (edgeAt code.left
        (rotateRowPorts code.left leftPosition)).val := by
    rw [← hsource, hnext, edgeAt_rotateRowPorts]
  have hright := numericRightFlagOfEdge_rawCode
    degrees weights code hcode
    (edgeAt code.left (rotateRowPorts code.left leftPosition))
  have hleft : leftPosition =
      (leftPortFlagEquiv degrees weights code hcode).symm
        (row, flag) :=
    matching_left_port_eq degrees weights code hcode row flag
  rw [← hleft]
  unfold numericMatchingGraphRotationAt
  simp only [RawCode.toNumeric, hdiv, hmod,
    numeric_matching_right_edge degrees weights code hcode row flag]
  change numericRightFlagOfEdge
      (code.right.map Row.toNumeric)
      (numericNextPortEdge (code.left.map Row.toNumeric)
        (numericPortLookup edge.val
          (numericPortTable (code.left.map Row.toNumeric)))) = _
  rw [hlookup, hnextEdge, hright]
  rfl

/-- The numeric successor at each valid numbered matching dart is exactly
the permutation that rotates the left graph vertex. -/
theorem numericMatchingGraphRotationAt_graphMap
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (dart : Fin (code.right.length * 2)) :
    numericMatchingGraphRotationAt code.toNumeric dart.val =
      ((graphMap degrees weights code hcode).rotation dart).val := by
  obtain ⟨⟨row, flag⟩, rfl⟩ :=
    finProdFinEquiv.surjective dart
  rw [numeric_matching_rotation_flag
    degrees weights code hcode row flag]
  simp [graphMap, graphDartFinEquiv,
    graphRotationSystem, transportPerm]

/-- The complete table printed by the certified RawCode TM2 is the
rotation table of the semantic matching graph map. -/
theorem rawCodeMatchingGraphRotationTable_graphMap
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    rawCodeMatchingGraphRotationTableProgram.run code =
      numericSuccessorTable
        (graphMap degrees weights code hcode).rotation := by
  have hlen :
      (numericMatchingPairingTable
        (code.right.map Row.toNumeric)).length =
          code.right.length * 2 := by
    have h := congrArg List.length
      (rawCodeMatchingPairingTable_graphMap
        degrees weights code hcode)
    simpa only [rawCodeMatchingPairingTableProgram_run,
      numericSuccessorTable_length,
      graphMap] using h
  change numericMatchingGraphRotationTableProgram.run
      code.toNumeric = _
  rw [numericMatchingGraphRotationTableProgram_run]
  change (numericMatchingPairingTable
      (code.right.map Row.toNumeric)).mapIdx
        (fun dart _ =>
          numericMatchingGraphRotationAt code.toNumeric dart) =
    numericSuccessorTable
      (graphMap degrees weights code hcode).rotation
  rw [List.mapIdx_eq_ofFn]
  unfold numericSuccessorTable
  rw [hlen]
  congr 1
  funext dart
  exact numericMatchingGraphRotationAt_graphMap
    degrees weights code hcode dart

end SymPlGH.Problem.Matching
