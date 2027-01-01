module

public import SymPlGH.Bridge.Numeric.NumericUndirectedComponentRootProgram
public import SymPlGH.Bridge.Finite.FiniteTrainFamilyShoreMixedNumericCutFilter
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.Finite

/-!
# Costed disjointness of a graph component and an anchor row

The complete edge and vertex rows determine the component of a requested
numeric start. The reached row is scanned against physically framed
anchor IDs. The result is true exactly when no anchor lies in that
component. A native bridge identifies anchor IDs with actual
fixed-palette darts.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericUndirectedUnanchoredProgram.N := natBitEncoding
open NumericUndirectedUnanchoredProgram
abbrev NumericUndirectedUnanchoredProgram.B := boolBitEncoding
abbrev NumericUndirectedUnanchoredProgram.Row := listBitEncoding N
abbrev NumericUndirectedUnanchoredProgram.Edge := prodBitEncoding N N
abbrev NumericUndirectedUnanchoredProgram.Edges := listBitEncoding Edge
abbrev NumericUndirectedUnanchoredProgram.Data := prodBitEncoding Edges Row
abbrev NumericUndirectedUnanchoredProgram.Tail := prodBitEncoding Row N
abbrev NumericUndirectedUnanchoredProgram.Input := prodBitEncoding Data Tail

/-- Return true iff no supplied anchor number belongs to the connected
component of the requested start. Every anchor test is paid for by its
framed entry, and the graph scan is source-paid by vertex frames. -/
noncomputable def numericUndirectedUnanchoredProgram :
    Program (((List (ℕ × ℕ) × List ℕ) ×
      (List ℕ × ℕ))) Bool Input B := by
  let data := projectFirst Data Tail
  let tail := projectSecond Data Tail
  let anchors := (projectFirst Row N).comp tail
  let start := (projectSecond Row N).comp tail
  let reached := numericUndirectedReachabilityProgram.comp
    (data.fanout start)
  let flags := (retainedWordRow numericCutIndexContainsProgram).comp
    (reached.fanout anchors)
  let trueProgram := constant Input B true
  let first := (firstIndexFramedList B).comp
    (trueProgram.fanout flags)
  let length := (lengthFramedList B).comp flags
  let contains := lessThan.comp (first.fanout length)
  exact (ofFiniteDomain B B Bool.not).comp contains

end SymPlGH.Bridge
