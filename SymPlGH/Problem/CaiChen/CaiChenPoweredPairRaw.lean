module

public import SymPlGH.Problem.CaiChen.CaiChenPoweredPairCSP
public import SymPlGH.Problem.GraphMatrix.GraphMatrixCSP

/-!
# Checked numeric code for the powered pair construction

The original graph code has one variable per vertex and one binary
constraint per edge occurrence. The output allocates `n` variables
per source vertex, one private variable per edge, and `power + 1`
copies of the fixed arity-`n+1` table per edge. Source loops and
parallel occurrences retain separate edge slots.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open scoped BigOperators

/-- The finite multigraph carried by an ordered binary source code. -/
def poweredPairSourceGraph (source : Code) :
    PlanarCounting.Statement.MultiGraph
      (Fin source.val.variableCount)
      (Fin source.val.constraints.length) where
  src := fun edge => source.val.variableAt source.prop edge
    ⟨0, by simp [binaryFamily]⟩
  dst := fun edge => source.val.variableAt source.prop edge
    ⟨1, by simp [binaryFamily]⟩

/-- The sole table label has arity `n + 1`. -/
def poweredPairTableFamily (n : ℕ) : IndexedArityFamily where
  signatureCount := 1
  arity := fun _ => n + 1

/-- The sole table has the fixed generated-function entries. -/
def poweredPairTableLanguage {K : Type*} {d n : ℕ}
    (f : (Fin (n + 1) → Fin d) → K) : WeightedLanguage K d where
  signatureCount := 1
  arity := fun _ => n + 1
  signature := fun _ => f

/-- The arity family of the powered pair language is the powered pair table family. -/
@[simp] theorem poweredPairTableLanguage_family
    {K : Type*} {d n : ℕ}
    (f : (Fin (n + 1) → Fin d) → K) :
    (poweredPairTableLanguage f).toIndexedArityFamily =
      poweredPairTableFamily n := rfl

/-- One table-copy slot chooses the first graph endpoint only for its
zero copy. All later slots choose the second endpoint. -/
def poweredPairSourceEndpoint (source : Code)
    (edge : Fin source.val.constraints.length)
    {power : ℕ} (copy : Fin (power + 1)) :
    Fin source.val.variableCount :=
  source.val.variableAt source.prop edge
    ⟨if copy = 0 then 0 else 1, by
      simp only [binaryFamily]
      split_ifs <;> omega⟩

/-- Copy zero of an edge starts at its source. -/
@[simp] theorem poweredPairSourceEndpoint_zero
    (source : Code) (edge : Fin source.val.constraints.length)
    {power : ℕ} :
    poweredPairSourceEndpoint source edge (0 : Fin (power + 1)) =
      (poweredPairSourceGraph source).src edge := by
  rfl

/-- The later copies of an edge end at its target. -/
@[simp] theorem poweredPairSourceEndpoint_succ
    (source : Code) (edge : Fin source.val.constraints.length)
    {power : ℕ} (copy : Fin power) :
    poweredPairSourceEndpoint source edge copy.succ =
      (poweredPairSourceGraph source).dst edge := by
  simp only [poweredPairSourceEndpoint, Fin.succ_ne_zero,
    ite_false, poweredPairSourceGraph]

/-- The fixed-length ordered scope: a vertex tuple followed by the
edge's private colour. -/
def poweredPairRawScope (n : ℕ) (source : Code)
    (edge : Fin source.val.constraints.length)
    {power : ℕ} (copy : Fin (power + 1)) : List ℕ :=
  List.ofFn fun port : Fin (n + 1) =>
    (Fin.snoc
      (α := fun _ => Fin (source.val.variableCount * n +
        source.val.constraints.length))
      (fun i : Fin n =>
        Fin.castAdd source.val.constraints.length
          (finProdFinEquiv
            (poweredPairSourceEndpoint source edge copy, i)))
      (Fin.natAdd (source.val.variableCount * n) edge)
      port).val

/-- One printed occurrence of the original source table. -/
def poweredPairRawConstraint (n : ℕ) (source : Code)
    (edge : Fin source.val.constraints.length)
    {power : ℕ} (copy : Fin (power + 1)) : RawConstraint :=
  { label := 0
    scope := poweredPairRawScope n source edge copy }

/-- Canonically numbered output, with source edge order preserved. -/
def poweredPairRawCode (n power : ℕ) (source : Code) : RawInstance where
  variableCount :=
    source.val.variableCount * n + source.val.constraints.length
  constraints := List.ofFn fun slot :
      Fin (source.val.constraints.length * (power + 1)) =>
    let pair := finProdFinEquiv.symm slot
    poweredPairRawConstraint n source pair.1 pair.2

/-- The powered pair constraints are well formed. -/
theorem poweredPairRawConstraint_wellFormed
    (n : ℕ) (source : Code)
    (edge : Fin source.val.constraints.length)
    {power : ℕ} (copy : Fin (power + 1)) :
    (poweredPairRawConstraint n source edge copy).WellFormed
      (poweredPairTableFamily n)
      (source.val.variableCount * n +
        source.val.constraints.length) := by
  refine { label_lt := ?_, scopeLength := ?_, variables_lt := ?_ }
  · simp [poweredPairRawConstraint, poweredPairTableFamily]
  · simp [poweredPairRawConstraint, poweredPairRawScope,
      poweredPairTableFamily]
  · intro value hvalue
    obtain ⟨port, rfl⟩ := List.mem_ofFn.mp hvalue
    exact (Fin.snoc
      (α := fun _ => Fin (source.val.variableCount * n +
        source.val.constraints.length))
      (fun i : Fin n =>
        Fin.castAdd source.val.constraints.length
          (finProdFinEquiv
            (poweredPairSourceEndpoint source edge copy, i)))
      (Fin.natAdd (source.val.variableCount * n) edge)
      port).isLt

/-- The powered pair code is well formed. -/
theorem poweredPairRawCode_wellFormed
    (n power : ℕ) (source : Code) :
    (poweredPairRawCode n power source).WellFormed
      (poweredPairTableFamily n) := by
  constructor
  intro item hitem
  obtain ⟨slot, rfl⟩ := List.mem_ofFn.mp hitem
  exact poweredPairRawConstraint_wellFormed n source
    (finProdFinEquiv.symm slot).1
    (finProdFinEquiv.symm slot).2

/-- Checked output code for the fixed one-table language. -/
def poweredPairCheckedCode (n power : ℕ) (source : Code) :
    RawInstance.CheckedInstance (poweredPairTableFamily n) :=
  ⟨poweredPairRawCode n power source,
    poweredPairRawCode_wellFormed n power source⟩

/-- The powered pair code has `n` variables per source variable plus one per source constraint. -/
@[simp] theorem poweredPairRawCode_variableCount
    (n power : ℕ) (source : Code) :
    (poweredPairRawCode n power source).variableCount =
      source.val.variableCount * n +
        source.val.constraints.length := rfl

/-- The powered pair code has `power + 1` constraints per edge. -/
@[simp] theorem poweredPairRawCode_constraints_length
    (n power : ℕ) (source : Code) :
    (poweredPairRawCode n power source).constraints.length =
      source.val.constraints.length * (power + 1) := by
  simp [poweredPairRawCode]

/-- Read a numbered table occurrence from the output code. -/
@[simp] theorem poweredPairRawCode_constraintAt
    (n power : ℕ) (source : Code)
    (slot : Fin (source.val.constraints.length * (power + 1))) :
    (poweredPairRawCode n power source).constraintAt
        ⟨slot.val, by simp [poweredPairRawCode]⟩ =
      poweredPairRawConstraint n source
        (finProdFinEquiv.symm slot).1
        (finProdFinEquiv.symm slot).2 := by
  simp [RawInstance.constraintAt, poweredPairRawCode,
    Encoding.Table.entry]

/-- Separate the vertex tuples from the private edge colours in a
numbered assignment. -/
def poweredPairNumberedAssignmentEquiv
    (vertexCount edgeCount n d : ℕ) :
    (Fin (vertexCount * n + edgeCount) → Fin d) ≃
      (Fin vertexCount → Fin n → Fin d) ×
        (Fin edgeCount → Fin d) :=
  ((Equiv.arrowCongr
      (finSumFinEquiv (m := vertexCount * n) (n := edgeCount)).symm
      (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow
      (Fin (vertexCount * n)) (Fin edgeCount) (Fin d))).trans
    (Equiv.prodCongr
      ((Equiv.arrowCongr
          (finProdFinEquiv (m := vertexCount) (n := n)).symm
          (Equiv.refl _)).trans
        (Equiv.curry (Fin vertexCount) (Fin n) (Fin d)))
      (Equiv.refl _))

/-- The vertex part of a numbered assignment at `(vertex, port)` is its value at the position of
    that pair in the first block. -/
@[simp] theorem poweredPairNumberedAssignmentEquiv_vertex
    {vertexCount edgeCount n d : ℕ}
    (assignment : Fin (vertexCount * n + edgeCount) → Fin d)
    (vertex : Fin vertexCount) (port : Fin n) :
    (poweredPairNumberedAssignmentEquiv
      vertexCount edgeCount n d assignment).1 vertex port =
      assignment (Fin.castAdd edgeCount
        (finProdFinEquiv (vertex, port))) := rfl

/-- The edge part of a numbered assignment at `edge` is its value at position `vertexCount * n +
    edge`. -/
@[simp] theorem poweredPairNumberedAssignmentEquiv_edge
    {vertexCount edgeCount n d : ℕ}
    (assignment : Fin (vertexCount * n + edgeCount) → Fin d)
    (edge : Fin edgeCount) :
    (poweredPairNumberedAssignmentEquiv
      vertexCount edgeCount n d assignment).2 edge =
      assignment (Fin.natAdd (vertexCount * n) edge) := rfl

end SymPlGH.Problem.CaiChen
