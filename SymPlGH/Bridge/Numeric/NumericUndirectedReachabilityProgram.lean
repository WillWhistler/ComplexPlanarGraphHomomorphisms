module

public import SymPlGH.Bridge.Numeric.NumericUndirectedReachFoldProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.Constant

/-!
# Complete costed numeric undirected reachability

A physically framed vertex row supplies one iteration marker per vertex.
The edge row may contain self-links and parallel edges. The total program
is polynomial in the complete input word, even for arbitrary malformed
numeric endpoint values. A separate graph theorem must identify its
output with the connected component on valid finite incidence rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericUndirectedReachabilityProgram.N := natBitEncoding
open NumericUndirectedReachabilityProgram
abbrev NumericUndirectedReachabilityProgram.Row := listBitEncoding N
abbrev NumericUndirectedReachabilityProgram.Edge := prodBitEncoding N N
abbrev NumericUndirectedReachabilityProgram.Edges := listBitEncoding Edge
abbrev NumericUndirectedReachabilityProgram.Data := prodBitEncoding Edges Row
abbrev NumericUndirectedReachabilityProgram.State := prodBitEncoding Edges Row
abbrev NumericUndirectedReachabilityProgram.Input := prodBitEncoding Data N

/-- The polynomial-time program sending `vertices` to `List.replicate vertices.length ()`. -/
noncomputable def numericUndirectedReachMarkersProgram :
    Program (List ℕ) (List Unit)
      Row (listBitEncoding unitBitEncoding) :=
  mapFramedList (constant N unitBitEncoding ())

/-- The reach markers program lists one marker per vertex. -/
@[simp] theorem numericUndirectedReachMarkersProgram_run
    (vertices : List ℕ) :
    numericUndirectedReachMarkersProgram.run vertices =
      List.replicate vertices.length () := by
  have hconstant :
      (constant N unitBitEncoding ()).run =
        (fun _ : ℕ => ()) := by
    funext value
    rfl
  simp [numericUndirectedReachMarkersProgram, hconstant]

/-- Reachability from a numeric start across at most one round per
physically supplied vertex frame. The full edge and vertex rows are
charged as input; no binary vertex count is expanded. -/
noncomputable def numericUndirectedReachabilityProgram :
    Program ((List (ℕ × ℕ) × List ℕ) × ℕ) (List ℕ)
      Input Row := by
  let data : Program _ _ Input Data := projectFirst Data N
  let start : Program _ _ Input N := projectSecond Data N
  let edges : Program _ _ Input Edges :=
    (projectFirst Edges Row).comp data
  let vertices : Program _ _ Input Row :=
    (projectSecond Edges Row).comp data
  let initial : Program _ _ Input State :=
    edges.fanout ((singletonFramedList N).comp start)
  let markers : Program _ _ Input
      (listBitEncoding unitBitEncoding) :=
    numericUndirectedReachMarkersProgram.comp vertices
  let folded : Program _ _ Input State :=
    numericUndirectedReachFoldProgram.comp
      (initial.fanout markers)
  exact (projectSecond Edges Row).comp folded

/-- The undirected reachability program computes the vertices reachable from the start. -/
@[simp] theorem numericUndirectedReachabilityProgram_run
    (edges : List (ℕ × ℕ)) (vertices : List ℕ)
    (start : ℕ) :
    numericUndirectedReachabilityProgram.run
        ((edges, vertices), start) =
      (stateAfter numericUndirectedReachMarkerStep
        (edges, [start])
        (List.replicate vertices.length ())).2 := by
  simp [numericUndirectedReachabilityProgram]

end SymPlGH.Bridge
