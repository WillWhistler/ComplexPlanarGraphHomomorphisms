module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteScan
public import SymPlGH.Problem.CSPFirstScopeProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Costed endpoint columns of a public graph code

The conflict/isolate scanner first needs the ordered source and
target endpoint columns. Each is a standard-TM2 projection of the
public raw binary-constraint list. This program is total on malformed
raw constraints; checked graph inputs have exactly two valid ports.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixDirectedBipartiteEndpointProgram := natBitEncoding
abbrev L_graphMatrixDirectedBipartiteEndpointProgram := listBitEncoding N_graphMatrixDirectedBipartiteEndpointProgram
abbrev GraphMatrixDirectedBipartiteEndpointProgram.C := RawConstraint.bitEncoding
open GraphMatrixDirectedBipartiteEndpointProgram
abbrev GraphMatrixDirectedBipartiteEndpointProgram.E := listBitEncoding C
abbrev GraphMatrixDirectedBipartiteEndpointProgram.Fields := prodBitEncoding unaryNatBitEncoding E

/-- Read the raw constraint list without changing its order or
encoding. -/
noncomputable def rawConstraintsProgram :
    Program RawInstance (List RawConstraint)
      RawInstance.complexityBitEncoding E := by
  let fields : Program (ℕ × List RawConstraint)
      (List RawConstraint) Fields E :=
    projectSecond unaryNatBitEncoding E
  refine {
    run := fun code => code.constraints
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := fun code : RawInstance => code.constraints)
      (raw := fields.outputSize)
    · intro _; rfl
    · intro _; rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := fun code : RawInstance => code.constraints)
      (raw := fields.polytime)
    · intro _; rfl
    · intro _; rfl

/-- `rawConstraintsProgram` returns the constraint list. -/
@[simp] theorem rawConstraintsProgram_run (code : RawInstance) :
    rawConstraintsProgram.run code = code.constraints := rfl

/-- Read one numbered endpoint from a raw constraint scope. An
absent position returns zero, making the machine total. -/
noncomputable def rawEndpointProgram (position : ℕ) :
    Program RawConstraint ℕ C N_graphMatrixDirectedBipartiteEndpointProgram := by
  let index := constant C N_graphMatrixDirectedBipartiteEndpointProgram position
  exact (selectFramedListGetD N_graphMatrixDirectedBipartiteEndpointProgram 0).comp
    (index.fanout RawConstraint.scopeProgram)

/-- The endpoint program reads an endpoint of a constraint. -/
@[simp] theorem rawEndpointProgram_run
    (position : ℕ) (item : RawConstraint) :
    (rawEndpointProgram position).run item =
      item.scope[position]?.getD 0 := by
  simp [rawEndpointProgram]

/-- Print one entire endpoint column in source-paid standard-TM2
time. Position zero is the directed source; position one the target. -/
noncomputable def rawEndpointRowProgram (position : ℕ) :
    Program RawInstance (List ℕ)
      RawInstance.complexityBitEncoding L_graphMatrixDirectedBipartiteEndpointProgram :=
  (mapFramedList (rawEndpointProgram position)).comp
    rawConstraintsProgram

/-- The raw endpoint row lists the endpoint at the given position of each constraint. -/
@[simp] theorem rawEndpointRowProgram_run
    (position : ℕ) (code : RawInstance) :
    (rawEndpointRowProgram position).run code =
      code.constraints.map
        (fun item => item.scope[position]?.getD 0) := by
  simp [rawEndpointRowProgram]

/-- The proof-erased checked graph code has the same physical source
word as its underlying raw instance. -/
noncomputable def endpointRowProgram (position : ℕ) :
    Program Code (List ℕ) bitEncoding L_graphMatrixDirectedBipartiteEndpointProgram := by
  have hpoly : PolytimeComputable bitEncoding L_graphMatrixDirectedBipartiteEndpointProgram
      (fun code : Code => code.val.constraints.map
        (fun item => item.scope[position]?.getD 0)) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun code : Code => code.val)
      (function := fun code : Code => code.val.constraints.map
        (fun item => item.scope[position]?.getD 0))
      (raw := (rawEndpointRowProgram position).polytime)
    · intro _; rfl
    · intro code
      simp
  exact Program.ofPolytime bitEncoding L_graphMatrixDirectedBipartiteEndpointProgram _ hpoly

/-- The endpoint row lists the endpoint at the given position of each constraint. -/
@[simp] theorem endpointRowProgram_run
    (position : ℕ) (code : Code) :
    (endpointRowProgram position).run code =
      code.val.constraints.map
        (fun item => item.scope[position]?.getD 0) := rfl

/-- The printed first endpoint column is exactly the first endpoint
of every checked edge occurrence. -/
theorem endpointRowProgram_source
    (code : Code) :
    (endpointRowProgram 0).run code =
      (edgesOfCode code).map fun edge => edge.1.val := by
  rw [endpointRowProgram_run,
    code.val.constraints_eq_ofFn_constraintAt]
  simp only [edgesOfCode, List.map_ofFn]
  congr 1
  funext index
  simp only [Function.comp_apply]
  rw [code.val.constraintAt_scope_eq_ofFn_variableAt
    code.prop index]
  simp [binaryFamily, List.ofFn_succ]

/-- The printed second endpoint column is exactly the second endpoint
of every checked edge occurrence. -/
theorem endpointRowProgram_target
    (code : Code) :
    (endpointRowProgram 1).run code =
      (edgesOfCode code).map fun edge => edge.2.val := by
  rw [endpointRowProgram_run,
    code.val.constraints_eq_ofFn_constraintAt]
  simp only [edgesOfCode, List.map_ofFn]
  congr 1
  funext index
  simp only [Function.comp_apply]
  rw [code.val.constraintAt_scope_eq_ofFn_variableAt
    code.prop index]
  simp [binaryFamily, List.ofFn_succ]

end SymPlGH.Problem.GraphMatrix
