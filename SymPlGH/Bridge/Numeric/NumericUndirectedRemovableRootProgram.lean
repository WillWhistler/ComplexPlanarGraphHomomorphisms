module

public import SymPlGH.Bridge.Numeric.NumericUndirectedUnanchoredProgram
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed candidate test for a removable undirected component root

Given physical edge, vertex and anchor rows, this standard-TM2 program
checks both that the requested start is the least name in its connected
component and that the component is disjoint from the anchor row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericUndirectedRemovableRootProgram.N := natBitEncoding
open NumericUndirectedRemovableRootProgram
abbrev NumericUndirectedRemovableRootProgram.B := boolBitEncoding
abbrev NumericUndirectedRemovableRootProgram.Row := listBitEncoding N
abbrev NumericUndirectedRemovableRootProgram.Edge := prodBitEncoding N N
abbrev NumericUndirectedRemovableRootProgram.Edges := listBitEncoding Edge
abbrev NumericUndirectedRemovableRootProgram.Data := prodBitEncoding Edges Row
abbrev NumericUndirectedRemovableRootProgram.Tail := prodBitEncoding Row N
abbrev NumericUndirectedRemovableRootProgram.Input := prodBitEncoding Data Tail

/-- A polynomial-time test of one requested candidate, with all graph
and anchor rows included in its encoded input. -/
noncomputable def numericUndirectedRemovableRootProgram :
    Program (((List (ℕ × ℕ) × List ℕ) ×
      (List ℕ × ℕ))) Bool Input B := by
  let data : Program _ _ Input Data := projectFirst Data Tail
  let tail : Program _ _ Input Tail := projectSecond Data Tail
  let start : Program _ _ Input N :=
    (projectSecond Row N).comp tail
  let componentRoot : Program _ _ Input N :=
    numericUndirectedComponentRootProgram.comp
      (data.fanout start)
  let isRoot : Program _ _ Input B :=
    equal.comp (componentRoot.fanout start)
  let both : Program _ _ (prodBitEncoding B B) B :=
    ofFiniteDomain (prodBitEncoding B B) B
      (fun pair => pair.1 && pair.2)
  exact both.comp
    (isRoot.fanout numericUndirectedUnanchoredProgram)

/-- The removable root test checks that the start is the root of its component and that the
    component is unanchored. -/
@[simp] theorem numericUndirectedRemovableRootProgram_run
    (edges : List (ℕ × ℕ)) (vertices anchors : List ℕ)
    (start : ℕ) :
    numericUndirectedRemovableRootProgram.run
        ((edges, vertices), (anchors, start)) =
      (decide (numericUndirectedComponentRootProgram.run
          ((edges, vertices), start) = start) &&
        numericUndirectedUnanchoredProgram.run
          ((edges, vertices), (anchors, start))) := by
  simp [numericUndirectedRemovableRootProgram]

end SymPlGH.Bridge
