module

public import SymPlGH.Bridge.Numeric.NumericRawComponentRootRowProgram
public import SymPlGH.Bridge.PlaneNumericFaceEndpointSemantics
public import SymPlGH.Statement.RelabelMachine

/-!
# Source-paid component roots of official edges

The left port table supplies one physical frame per valid edge. The
root of edge `e` is the component root printed at its left dart
`2*e`. Total numeric lookup gives defined output on malformed codes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Complexity.Structured

abbrev N_numericRawEdgeComponentRootRowProgram := natBitEncoding
abbrev LN_numericRawEdgeComponentRootRowProgram := listBitEncoding N_numericRawEdgeComponentRootRowProgram
abbrev NumericRawEdgeComponentRootRowProgram.Input := prodBitEncoding LN_numericRawEdgeComponentRootRowProgram N_numericRawEdgeComponentRootRowProgram
open NumericRawEdgeComponentRootRowProgram
abbrev NumericRawEdgeComponentRootRowProgram.Port := prodBitEncoding N_numericRawEdgeComponentRootRowProgram (prodBitEncoding N_numericRawEdgeComponentRootRowProgram N_numericRawEdgeComponentRootRowProgram)

/-- Look up the component root at an edge's left dart. -/
noncomputable def numericRawEdgeComponentRootAtProgram :
    Program (List ℕ × ℕ) ℕ Input N_numericRawEdgeComponentRootRowProgram := by
  let roots : Program _ _ Input LN_numericRawEdgeComponentRootRowProgram := projectFirst LN_numericRawEdgeComponentRootRowProgram N_numericRawEdgeComponentRootRowProgram
  let edge : Program _ _ Input N_numericRawEdgeComponentRootRowProgram := projectSecond LN_numericRawEdgeComponentRootRowProgram N_numericRawEdgeComponentRootRowProgram
  let doubled := add.comp (edge.fanout edge)
  exact numericImageProgram.comp (roots.fanout doubled)

/-- The edge root is the root of its first dart. -/
@[simp] theorem numericRawEdgeComponentRootAtProgram_run
    (roots : List ℕ) (edge : ℕ) :
    numericRawEdgeComponentRootAtProgram.run (roots, edge) =
      roots[2 * edge]?.getD 0 := by
  simp [numericRawEdgeComponentRootAtProgram,
    numericImageProgram, Nat.two_mul]

/-- Physical zero-based indices of a complete port-record row. -/
noncomputable def numericPortIndexRowProgram :
    Program (List NumericPortRecord) (List ℕ)
      (listBitEncoding Port) LN_numericRawEdgeComponentRootRowProgram :=
  (mapFramedList (projectFirst N_numericRawEdgeComponentRootRowProgram Port)).comp
    (enumerateFramedList Port)

/-- The port index program lists the indices of the ports. -/
@[simp] theorem numericPortIndexRowProgram_run
    (ports : List NumericPortRecord) :
    numericPortIndexRowProgram.run ports =
      List.range ports.length := by
  simp [numericPortIndexRowProgram,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    Function.comp_def, List.map_coe_finRange_eq_range]

/-- Print the component-root label of every official edge from its
physical left-port frame. -/
noncomputable def numericRawEdgeComponentRootRowProgram :
    Program NumericCode (List ℕ)
      numericCodeBitEncoding LN_numericRawEdgeComponentRootRowProgram := by
  let left := numericSideProgram false
  let ports := numericPortTableProgram.comp left
  let edges := numericPortIndexRowProgram.comp ports
  let roots := numericRawComponentRootRowProgram
  exact (retainedWordRow numericRawEdgeComponentRootAtProgram).comp
    (roots.fanout edges)

/-- The edge root row lists the component root of every edge. -/
@[simp] theorem numericRawEdgeComponentRootRowProgram_run
    (raw : NumericCode) :
    numericRawEdgeComponentRootRowProgram.run raw =
      (List.range (numericPortTable raw.2.1).length).map
        (fun edge =>
          (numericRawComponentRootRowProgram.run raw)[2 * edge]?.getD 0) := by
  simp only [numericRawEdgeComponentRootRowProgram,
    Program.comp_run, Program.fanout_run,
    retainedWordRow_run,
    numericRawEdgeComponentRootAtProgram_run,
    numericPortIndexRowProgram_run,
    numericSideProgram, numericPortTableProgram_run]
  rfl

end SymPlGH.Bridge
