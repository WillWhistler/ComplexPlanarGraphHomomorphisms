module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCableSideProgram
public import SymPlGH.Problem.CSPFirstScopeProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# TM2 printing of one cable graph constraint

The total row client reads the first two numeric scope entries,
defaults to zero on malformed rows, prints both fixed-width cable
sides, and gives the new row label zero. On a checked binary graph
row its scope is the exact `cableScope` from the semantic compiler.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_graphMatrixCableRowProgram := natBitEncoding
abbrev L_graphMatrixCableRowProgram := listBitEncoding N_graphMatrixCableRowProgram
abbrev GraphMatrixCableRowProgram.C := RawConstraint.bitEncoding
open GraphMatrixCableRowProgram

noncomputable def cableEndpointProgram (position : ℕ) :
    Program RawConstraint ℕ C N_graphMatrixCableRowProgram := by
  let scope := RawConstraint.scopeProgram
  let fixedPosition : Program RawConstraint ℕ C N_graphMatrixCableRowProgram :=
    constant C N_graphMatrixCableRowProgram position
  exact (selectFramedListGetD N_graphMatrixCableRowProgram 0).comp
    (fixedPosition.fanout scope)

@[simp] theorem cableEndpointProgram_run
    (position : ℕ) (row : RawConstraint) :
    (cableEndpointProgram position).run row =
      row.scope[position]?.getD 0 := by
  simp [cableEndpointProgram]

/-- Total raw cable scope for a prospective binary row. -/
def rawCableScope (k : ℕ) (row : RawConstraint) : List ℕ :=
  (List.ofFn fun slot : Fin k =>
    slot.val + k * (row.scope[0]?.getD 0)) ++
  (List.ofFn fun slot : Fin k =>
    slot.val + k * (row.scope[1]?.getD 0))

/-- Total row transform, with no graph-validity assumption. -/
def rawCableRow (k : ℕ) (row : RawConstraint) : RawConstraint :=
  { label := 0, scope := rawCableScope k row }

/-- The exact standard-TM2 row writer assembled from the fixed-side
printer, framed selection, framed append and product encoding. -/
noncomputable def rawCableRowProgram (k : ℕ) :
    Program RawConstraint RawConstraint C C := by
  let first := (cableSideProgram k).comp (cableEndpointProgram 0)
  let second := (cableSideProgram k).comp (cableEndpointProgram 1)
  let scope := (appendFramedList N_graphMatrixCableRowProgram).comp (first.fanout second)
  let label : Program RawConstraint ℕ C N_graphMatrixCableRowProgram := constant C N_graphMatrixCableRowProgram 0
  let fields := label.fanout scope
  refine {
    run := rawCableRow k
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := id) (function := rawCableRow k)
      (raw := fields.outputSize)
    · intro row; rfl
    · intro row
      change (prodBitEncoding N_graphMatrixCableRowProgram L_graphMatrixCableRowProgram).encode (fields.run row) =
        C.encode (rawCableRow k row)
      simp [fields, label, scope, first, second,
        rawCableRow, rawCableScope]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := rawCableRow k)
      (raw := fields.polytime)
    · intro row; rfl
    · intro row
      change (prodBitEncoding N_graphMatrixCableRowProgram L_graphMatrixCableRowProgram).encode (fields.run row) =
        C.encode (rawCableRow k row)
      simp [fields, label, scope, first, second,
        rawCableRow, rawCableScope]
      rfl

/-- `rawCableRowProgram` computes `rawCableRow`. -/
@[simp] theorem rawCableRowProgram_run (k : ℕ)
    (row : RawConstraint) :
    (rawCableRowProgram k).run row = rawCableRow k row := rfl

/-- On a checked binary occurrence, the total row client's scope is
the exact printed cable scope. -/
theorem rawCableRow_ofGraphEdge {n k : ℕ}
    (edge : Fin n × Fin n) :
    rawCableRow k
      { label := 0, scope := [edge.1.val, edge.2.val] } =
      { label := 0, scope := cableScope (k := k) edge } := by
  simp [rawCableRow, rawCableScope, cableScope, finProdFinEquiv]

end SymPlGH.Problem.GraphMatrix
