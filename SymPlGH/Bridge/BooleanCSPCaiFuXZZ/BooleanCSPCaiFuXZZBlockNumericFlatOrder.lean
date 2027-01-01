module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZCapOrderedEdgeReadout
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZBlockNumericIndexedProgram

/-! Product-order readout for the paid XZZ block fold. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom.Complexity

private theorem xzzFinProdSymm_of_flat
    {m n : ℕ} (row : Fin m) (column : Fin n) :
    finProdFinEquiv.symm
      (⟨row.val * n + column.val,
        by
          have hmul : row.val * n + n ≤ m * n := by
            calc
              row.val * n + n = (row.val + 1) * n := by ring
              _ ≤ m * n := Nat.mul_le_mul_right n (by omega)
          have := column.isLt
          omega⟩ : Fin (m * n)) =
      (row, column) := by
  have hindex : finProdFinEquiv (row, column) =
      (⟨row.val * n + column.val, by
          have hmul : row.val * n + n ≤ m * n := by
            calc
              row.val * n + n = (row.val + 1) * n := by ring
              _ ≤ m * n := Nat.mul_le_mul_right n (by omega)
          have := column.isLt
          omega⟩ : Fin (m * n)) := by
    apply Fin.ext
    simp [finProdFinEquiv_apply_val]
    ring
  rw [← hindex]
  exact Equiv.symm_apply_apply _ _

/-- The physical occurrence-major/local-edge-major block row is the
canonical product-ordinal list consumed by the typed replacement-edge
equivalence. In particular, parallel host edges retain distinct row
positions even when their endpoint pairs coincide. -/
theorem xzzNumericBlockRows_eq_productOrder
    (hostVertices offset privateCount : ℕ)
    (localEdges hostEdges : List (ℕ × ℕ)) :
    (hostEdges.mapIdx fun index hostEdge =>
      localEdges.map
        (xzzNumericBlockEdge hostVertices hostEdge
          (offset + index * privateCount))).flatten =
      List.ofFn (fun ordinal : Fin (hostEdges.length * localEdges.length) =>
        let pair := finProdFinEquiv.symm ordinal
        xzzNumericBlockEdge hostVertices (hostEdges.get pair.1)
          (offset + pair.1.val * privateCount)
          (localEdges.get pair.2)) := by
  rw [List.ofFn_mul]
  simp only [List.mapIdx_eq_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext row
  rw [← List.ofFn_getElem_eq_map]
  apply List.ofFn_inj.mpr
  funext column
  rw [xzzFinProdSymm_of_flat]
  rfl

/-- Direct readout at one occurrence and one local edge, using their
product ordinal rather than searching endpoint values. -/
theorem xzzNumericBlockRows_getElem?
    (hostVertices offset privateCount : ℕ)
    (localEdges hostEdges : List (ℕ × ℕ))
    (row : Fin hostEdges.length) (column : Fin localEdges.length) :
    ((hostEdges.mapIdx fun index hostEdge =>
      localEdges.map
        (xzzNumericBlockEdge hostVertices hostEdge
          (offset + index * privateCount))).flatten)[
          row.val * localEdges.length + column.val]? =
      some (xzzNumericBlockEdge hostVertices (hostEdges.get row)
        (offset + row.val * privateCount) (localEdges.get column)) := by
  rw [xzzNumericBlockRows_eq_productOrder]
  have hlt : row.val * localEdges.length + column.val <
      hostEdges.length * localEdges.length := by
    have hmul : row.val * localEdges.length + localEdges.length ≤
        hostEdges.length * localEdges.length := by
      calc
        row.val * localEdges.length + localEdges.length =
            (row.val + 1) * localEdges.length := by ring
        _ ≤ hostEdges.length * localEdges.length :=
          Nat.mul_le_mul_right _ (by omega)
    have := column.isLt
    omega
  simp only [List.getElem?_ofFn, dite_eq_left hlt]
  rw [xzzFinProdSymm_of_flat]

/-- There is one block row per host edge. -/
@[simp] theorem xzzNumericBlockRows_length
    (hostVertices offset privateCount : ℕ)
    (localEdges hostEdges : List (ℕ × ℕ)) :
    (hostEdges.mapIdx fun index hostEdge =>
      localEdges.map
        (xzzNumericBlockEdge hostVertices hostEdge
          (offset + index * privateCount))).flatten.length =
      hostEdges.length * localEdges.length := by
  rw [xzzNumericBlockRows_eq_productOrder]
  simp

/-- Read one cross-block edge at its exact occurrence/local ordinal. -/
theorem xzzTwoBlockNumericCode_cross_getElem?
    (host cross cycle : GraphCode) (crossCount : ℕ)
    (row : Fin (host.edges.take crossCount).length)
    (column : Fin cross.edges.length) :
    (xzzTwoBlockNumericCode host cross cycle crossCount).edges[
      row.val * cross.edges.length + column.val]? =
      some (xzzNumericBlockEdge host.vertices
        ((host.edges.take crossCount).get row)
        (row.val * (cross.vertices - 2)) (cross.edges.get column)) := by
  simp only [xzzTwoBlockNumericCode]
  rw [List.getElem?_append]
  have hlt : row.val * cross.edges.length + column.val <
      (host.edges.take crossCount).length * cross.edges.length := by
    have hmul : row.val * cross.edges.length + cross.edges.length ≤
        (host.edges.take crossCount).length * cross.edges.length := by
      calc
        row.val * cross.edges.length + cross.edges.length =
            (row.val + 1) * cross.edges.length := by ring
        _ ≤ (host.edges.take crossCount).length * cross.edges.length :=
          Nat.mul_le_mul_right _ (by omega)
    have := column.isLt
    omega
  have hleftLen :
      (List.mapIdx
        (fun index hostEdge =>
          List.map (xzzNumericBlockEdge host.vertices hostEdge
            (index * (cross.vertices - 2))) cross.edges)
        (host.edges.take crossCount)).flatten.length =
      (host.edges.take crossCount).length * cross.edges.length := by
    simpa only [zero_add] using
      xzzNumericBlockRows_length host.vertices 0 (cross.vertices - 2)
        cross.edges (host.edges.take crossCount)
  rw [hleftLen]
  simp only [ite_eq_left hlt]
  simpa only [zero_add] using
    xzzNumericBlockRows_getElem? host.vertices 0 (cross.vertices - 2)
      cross.edges (host.edges.take crossCount) row column

/-- Read one cycle-block edge after all cross-block rows. -/
theorem xzzTwoBlockNumericCode_cycle_getElem?
    (host cross cycle : GraphCode) (crossCount : ℕ)
    (row : Fin (host.edges.drop crossCount).length)
    (column : Fin cycle.edges.length) :
    (xzzTwoBlockNumericCode host cross cycle crossCount).edges[
      (host.edges.take crossCount).length * cross.edges.length +
        row.val * cycle.edges.length + column.val]? =
      some (xzzNumericBlockEdge host.vertices
        ((host.edges.drop crossCount).get row)
        ((host.edges.take crossCount).length * (cross.vertices - 2) +
          row.val * (cycle.vertices - 2)) (cycle.edges.get column)) := by
  simp only [xzzTwoBlockNumericCode]
  rw [List.getElem?_append]
  have hnot : ¬ ((host.edges.take crossCount).length * cross.edges.length +
      row.val * cycle.edges.length + column.val <
        (host.edges.take crossCount).length * cross.edges.length) := by omega
  have hleftLen :
      (List.mapIdx
        (fun index hostEdge =>
          List.map (xzzNumericBlockEdge host.vertices hostEdge
            (index * (cross.vertices - 2))) cross.edges)
        (host.edges.take crossCount)).flatten.length =
      (host.edges.take crossCount).length * cross.edges.length := by
    simpa only [zero_add] using
      xzzNumericBlockRows_length host.vertices 0 (cross.vertices - 2)
        cross.edges (host.edges.take crossCount)
  rw [hleftLen]
  simp only [ite_eq_right hnot]
  rw [show (host.edges.take crossCount).length * cross.edges.length +
      row.val * cycle.edges.length + column.val -
      (host.edges.take crossCount).length * cross.edges.length =
      row.val * cycle.edges.length + column.val by omega]
  exact xzzNumericBlockRows_getElem? host.vertices
    ((host.edges.take crossCount).length * (cross.vertices - 2))
    (cycle.vertices - 2) cycle.edges (host.edges.drop crossCount)
    row column

end SymPlGH.Bridge
