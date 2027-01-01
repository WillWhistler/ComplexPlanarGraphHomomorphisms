module

public import SymPlGH.Bridge.Numeric.NumericDirectedReachFoldProgram
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.Constant

/-!
# Fixed-round directed reachability on numeric edges

The number of rounds is a fixed parameter of the program. In W4 it
is the finite train palette's maximal hop count. Edge rows are
framed input, and every round is implemented by the standard two-tape
threaded fold rather than by a computational oracle.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericDirectedReachabilityProgram.N := natBitEncoding
open NumericDirectedReachabilityProgram
abbrev NumericDirectedReachabilityProgram.Row := listBitEncoding N
abbrev NumericDirectedReachabilityProgram.Edge := prodBitEncoding N N
abbrev NumericDirectedReachabilityProgram.Edges := listBitEncoding Edge
abbrev NumericDirectedReachabilityProgram.State := prodBitEncoding Edges Row
abbrev NumericDirectedReachabilityProgram.Input := prodBitEncoding Edges N
abbrev NumericDirectedReachabilityProgram.Markers := listBitEncoding unitBitEncoding

/-- Closure under a fixed number of scans of a supplied ordered edge
row. The numeric start need not be a valid endpoint. -/
noncomputable def numericDirectedReachabilityProgram (rounds : ℕ) :
    Program (List (ℕ × ℕ) × ℕ) (List ℕ)
      Input Row := by
  let edges : Program _ _ Input Edges := projectFirst Edges N
  let start : Program _ _ Input N := projectSecond Edges N
  let initial : Program _ _ Input State :=
    edges.fanout ((singletonFramedList N).comp start)
  let markers : Program _ _ Input Markers :=
    constant Input Markers (List.replicate rounds ())
  let folded : Program _ _ Input State :=
    numericDirectedReachFoldProgram.comp
      (initial.fanout markers)
  exact (projectSecond Edges Row).comp folded

/-- The reachability program runs the given number of rounds. -/
@[simp] theorem numericDirectedReachabilityProgram_run
    (rounds : ℕ) (edges : List (ℕ × ℕ)) (start : ℕ) :
    (numericDirectedReachabilityProgram rounds).run
        (edges, start) =
      (stateAfter numericDirectedReachMarkerStep
        (edges, [start])
        (List.replicate rounds ())).2 := by
  simp [numericDirectedReachabilityProgram]

end SymPlGH.Bridge
