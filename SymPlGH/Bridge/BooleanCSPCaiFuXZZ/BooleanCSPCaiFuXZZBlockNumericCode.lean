module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZNumericGraphRecode
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZMainNumericFold

/-! Numeric edge-block replacement for the XZZ query. The host rows
are cross edges followed by polygon sides. Each row receives an ordered
two-terminal capped block, with every private vertex numbered after the
unchanged host vertices. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom.Complexity

/-- Embed a local block endpoint into one host edge. Local vertices zero
and one are the two exposed terminals; all other local vertices are
private to this exact host-edge occurrence. -/
def xzzNumericBlockEndpoint (hostVertices : ℕ)
    (hostEdge : ℕ × ℕ) (privateBase localVertex : ℕ) : ℕ :=
  if localVertex = 0 then hostEdge.1
  else if localVertex = 1 then hostEdge.2
  else hostVertices + privateBase + (localVertex - 2)

/-- The numeric host edge of a local block edge. -/
def xzzNumericBlockEdge (hostVertices : ℕ)
    (hostEdge : ℕ × ℕ) (privateBase : ℕ)
    (localEdge : ℕ × ℕ) : ℕ × ℕ :=
  (xzzNumericBlockEndpoint hostVertices hostEdge privateBase localEdge.1,
    xzzNumericBlockEndpoint hostVertices hostEdge privateBase localEdge.2)

/-- Cross-block interiors are allocated in the first occurrence order;
cycle-block interiors follow them. The corresponding edge rows use the
same cross-before-cycle, occurrence-major, local-edge-major order. -/
def xzzTwoBlockNumericCode (host cross cycle : GraphCode)
    (crossCount : ℕ) : GraphCode :=
  let crossRows := host.edges.take crossCount
  let cycleRows := host.edges.drop crossCount
  let crossPrivate := cross.vertices - 2
  let cyclePrivate := cycle.vertices - 2
  { vertices := host.vertices + crossRows.length * crossPrivate +
      cycleRows.length * cyclePrivate
    edges :=
      (crossRows.mapIdx fun index hostEdge =>
        cross.edges.map
          (xzzNumericBlockEdge host.vertices hostEdge
            (index * crossPrivate))).flatten ++
      (cycleRows.mapIdx fun index hostEdge =>
        cycle.edges.map
          (xzzNumericBlockEdge host.vertices hostEdge
            (crossRows.length * crossPrivate + index * cyclePrivate))).flatten }

/-- The two-block numeric code has the host vertices plus `cross.vertices - 2` per crossed host
    edge and `cycle.vertices - 2` per later host edge. -/
@[simp] theorem xzzTwoBlockNumericCode_vertices
    (host cross cycle : GraphCode) (crossCount : ℕ) :
    (xzzTwoBlockNumericCode host cross cycle crossCount).vertices =
      host.vertices + (host.edges.take crossCount).length * (cross.vertices - 2) +
        (host.edges.drop crossCount).length * (cycle.vertices - 2) := rfl

/-- The two-block numeric code has one cross block's edges for each of the first `crossCount` host
    edges and one cycle block's edges for each later host edge. -/
theorem xzzTwoBlockNumericCode_edges_length
    (host cross cycle : GraphCode) (crossCount : ℕ) :
    (xzzTwoBlockNumericCode host cross cycle crossCount).edges.length =
      (host.edges.take crossCount).length * cross.edges.length +
        (host.edges.drop crossCount).length * cycle.edges.length := by
  simp [xzzTwoBlockNumericCode, List.length_flatten,
    List.mapIdx_eq_ofFn, List.map_ofFn, List.sum_ofFn]

/-- Exact cross-before-cycle numeric graph that the source-paid query
printer must emit. The cap lengths are literal repeat counts, so the
source program can obtain the blocks from unit-marker lists. -/
def xzzFig3NumericReplacementCode
    (rotation : List ℕ) (s t : ℕ) : GraphCode :=
  xzzTwoBlockNumericCode
    (xzzDoublePolygonNumericCode rotation)
    (xzzCapNumericGraphCode (xzzFig3MainNumericCode t))
    (xzzCapNumericGraphCode (xzzFig3MainNumericCode s))
    rotation.length

/-- The numeric replacement code has `rotation.length * (50 + 24 * s + 12 * t)` vertices. -/
theorem xzzFig3NumericReplacementCode_vertexCount
    (rotation : List ℕ) (s t : ℕ) :
    (xzzFig3NumericReplacementCode rotation s t).vertices =
      rotation.length * (50 + 24 * s + 12 * t) := by
  have htake :
      ((xzzDoublePolygonNumericCode rotation).edges.take rotation.length).length =
        rotation.length := by
    rw [List.length_take, xzzDoublePolygonNumericCode_edges_length]
    omega
  have hdrop :
      ((xzzDoublePolygonNumericCode rotation).edges.drop rotation.length).length =
        2 * rotation.length := by
    rw [List.length_drop, xzzDoublePolygonNumericCode_edges_length]
    omega
  simp [xzzFig3NumericReplacementCode, htake, hdrop,
    xzzTwoBlockNumericCode_vertices,
    xzzFig3MainNumericCode, xzzCapNumericGraphCode]
  ring

/-- The numeric replacement code has `rotation.length * (75 + 36 * s + 18 * t)` edges. -/
theorem xzzFig3NumericReplacementCode_edgeCount
    (rotation : List ℕ) (s t : ℕ) :
    (xzzFig3NumericReplacementCode rotation s t).edges.length =
      rotation.length * (75 + 36 * s + 18 * t) := by
  have htake :
      ((xzzDoublePolygonNumericCode rotation).edges.take rotation.length).length =
        rotation.length := by
    rw [List.length_take, xzzDoublePolygonNumericCode_edges_length]
    omega
  have hdrop :
      ((xzzDoublePolygonNumericCode rotation).edges.drop rotation.length).length =
        2 * rotation.length := by
    rw [List.length_drop, xzzDoublePolygonNumericCode_edges_length]
    omega
  rw [xzzFig3NumericReplacementCode,
    xzzTwoBlockNumericCode_edges_length, htake, hdrop]
  simp [xzzFig3MainNumericCode, xzzCapNumericGraphCode,
    xzzCapSuffix]
  ring

end SymPlGH.Bridge
