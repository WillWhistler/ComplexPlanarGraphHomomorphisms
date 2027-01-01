module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCanonicalCSP
public import SymPlGH.Problem.NumericGraphParityProgram
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Paid canonical incidence scope scanner

The public edge row supplies physical frames for each candidate edge ID.
The retained vertex number filters source ends and target ends in two
passes. Appending the passes counts each loop twice.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open SymPlGH.Complexity.Structured

abbrev N_binaryMixedHolantCanonicalScopeProgram := SymPlGH.natBitEncoding
abbrev BinaryMixedHolantCanonicalScopeProgram.NN := SymPlGH.prodBitEncoding N_binaryMixedHolantCanonicalScopeProgram N_binaryMixedHolantCanonicalScopeProgram
open BinaryMixedHolantCanonicalScopeProgram
abbrev BinaryMixedHolantCanonicalScopeProgram.Edges := SymPlGH.listBitEncoding NN
abbrev BinaryMixedHolantCanonicalScopeProgram.Client := SymPlGH.prodBitEncoding N_binaryMixedHolantCanonicalScopeProgram Edges
abbrev BinaryMixedHolantCanonicalScopeProgram.Numbered := SymPlGH.prodBitEncoding N_binaryMixedHolantCanonicalScopeProgram NN
abbrev BinaryMixedHolantCanonicalScopeProgram.NumberedRow := SymPlGH.listBitEncoding Numbered
abbrev ContextEntry := SymPlGH.prodBitEncoding Client Numbered
abbrev BinaryMixedHolantCanonicalScopeProgram.Scope := SymPlGH.listBitEncoding N_binaryMixedHolantCanonicalScopeProgram

/-- Literal numeric scope readout for one endpoint side. -/
def binaryMixedNumericEndScope (first : Bool)
    (vertex : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  ((edges.mapIdx fun index edge => (index, edge)).filter fun entry =>
    decide (vertex = if first then entry.2.1 else entry.2.2)).map Prod.fst

/-- The two endpoint passes, source before target. -/
def binaryMixedNumericScope
    (vertex : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  binaryMixedNumericEndScope true vertex edges ++
    binaryMixedNumericEndScope false vertex edges

noncomputable def endpointMatchesProgram (first : Bool) :
    Program ((ℕ × List (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))) Bool
      ContextEntry SymPlGH.boolBitEncoding := by
  let context := projectFirst Client Numbered
  let entry := projectSecond Client Numbered
  let vertex := (projectFirst N_binaryMixedHolantCanonicalScopeProgram Edges).comp context
  let edge := (projectSecond N_binaryMixedHolantCanonicalScopeProgram NN).comp entry
  let endpoint := (if first then projectFirst N_binaryMixedHolantCanonicalScopeProgram N_binaryMixedHolantCanonicalScopeProgram else projectSecond N_binaryMixedHolantCanonicalScopeProgram N_binaryMixedHolantCanonicalScopeProgram).comp edge
  exact equal.comp (vertex.fanout endpoint)

@[simp] theorem endpointMatchesProgram_run
    (first : Bool) (vertex : ℕ) (edges : List (ℕ × ℕ))
    (index source target : ℕ) :
    (endpointMatchesProgram first).run
      ((vertex, edges), (index, (source, target))) =
      decide (vertex = if first then source else target) := by
  cases first <;> rfl

/-- One framed-list filter pass over the public ordered edge row. -/
noncomputable def binaryMixedNumericEndScopeProgram (first : Bool) :
    Program (ℕ × List (ℕ × ℕ)) (List ℕ) Client Scope := by
  let edges := projectSecond N_binaryMixedHolantCanonicalScopeProgram Edges
  let numbered : Program (ℕ × List (ℕ × ℕ))
      (List (ℕ × (ℕ × ℕ))) Client NumberedRow :=
    (enumerateFramedList NN).comp edges
  let selected := retainedFramedFilter Client Numbered numbered
    (endpointMatchesProgram first)
  exact (mapFramedList (projectFirst N_binaryMixedHolantCanonicalScopeProgram NN)).comp selected

/-- Running `binaryMixedNumericEndScopeProgram` on `(vertex, edges)` returns
    `binaryMixedNumericEndScope first vertex edges`. -/
@[simp] theorem binaryMixedNumericEndScopeProgram_run
    (first : Bool) (vertex : ℕ) (edges : List (ℕ × ℕ)) :
    (binaryMixedNumericEndScopeProgram first).run (vertex, edges) =
      binaryMixedNumericEndScope first vertex edges := by
  cases first <;>
    simp [binaryMixedNumericEndScopeProgram,
      binaryMixedNumericEndScope, endpointMatchesProgram]

/-- Source-paid scan of both incident-port sides, preserving each
parallel edge occurrence and both ends of a loop. -/
noncomputable def binaryMixedNumericScopeProgram :
    Program (ℕ × List (ℕ × ℕ)) (List ℕ) Client Scope :=
  (appendFramedList N_binaryMixedHolantCanonicalScopeProgram).comp
    ((binaryMixedNumericEndScopeProgram true).fanout
      (binaryMixedNumericEndScopeProgram false))

/-- Running `binaryMixedNumericScopeProgram` on `(vertex, edges)` returns `binaryMixedNumericScope
    vertex edges`. -/
@[simp] theorem binaryMixedNumericScopeProgram_run
    (vertex : ℕ) (edges : List (ℕ × ℕ)) :
    binaryMixedNumericScopeProgram.run (vertex, edges) =
      binaryMixedNumericScope vertex edges := by
  simp [binaryMixedNumericScopeProgram, binaryMixedNumericScope]

/-- The paid source-end scan is the numeric erasure of the typed
canonical source-end edge-ID row. -/
theorem binaryMixedNumericSourceScope_eq_typed
    (graph : GraphCode) (vertex : ℕ) :
    binaryMixedNumericEndScope true vertex graph.edges =
      (binaryMixedSourceEdges graph vertex).map Fin.val := by
  simp only [binaryMixedNumericEndScope, binaryMixedSourceEdges,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    List.filter_map, List.map_map]
  simp [Function.comp_def, eq_comm]

/-- Likewise for target ends. -/
theorem binaryMixedNumericTargetScope_eq_typed
    (graph : GraphCode) (vertex : ℕ) :
    binaryMixedNumericEndScope false vertex graph.edges =
      (binaryMixedTargetEdges graph vertex).map Fin.val := by
  simp only [binaryMixedNumericEndScope, binaryMixedTargetEdges,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    List.filter_map, List.map_map]
  simp [Function.comp_def, eq_comm]

/-- The two-pass paid scope is literally the checked numeric CSP scope. -/
theorem binaryMixedNumericScope_eq_typed
    (graph : GraphCode) (vertex : ℕ) :
    binaryMixedNumericScope vertex graph.edges =
      (binaryMixedCanonicalScope graph vertex).map Fin.val := by
  rw [binaryMixedNumericScope, binaryMixedCanonicalScope,
    List.map_append,
    binaryMixedNumericSourceScope_eq_typed,
    binaryMixedNumericTargetScope_eq_typed]

end SymPlGH.GHStatement
