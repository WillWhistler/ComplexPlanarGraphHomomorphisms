module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedPinning
public import SymPlGH.Core.Finite.FinitePowerSums
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Encoding.Subtype

/-!
# Standard-machine writer for fixed rooted graph joins

The left graph is a variable public checked graph code. A fixed rooted
test graph is appended at its root. The machine retains every left
constraint occurrence verbatim, shifts each nonroot test endpoint by
the left vertex count, and increments the unary count by the fixed
number of test nonroot vertices.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- Numeric index of a vertex in a fixed rooted test after joining
it to a left graph with the specified vertex count. -/
def shiftedTestIndex {m : ℕ} (leftCount : ℕ)
    (vertex : Fin (m + 1)) : ℕ :=
  Fin.cases 0 (fun j : Fin m => leftCount + j.val) vertex

/-- The shifted index of the root is zero. -/
@[simp] theorem shiftedTestIndex_zero (m leftCount : ℕ) :
    shiftedTestIndex (m := m) leftCount 0 = 0 := rfl

/-- Non-root test indices are shifted by the left count. -/
@[simp] theorem shiftedTestIndex_succ {m : ℕ}
    (leftCount : ℕ) (j : Fin m) :
    shiftedTestIndex leftCount j.succ = leftCount + j.val := rfl

/-- One fixed test endpoint, printed from the unary left vertex count
as a canonical binary natural. -/
noncomputable def shiftedTestIndexProgram {m : ℕ}
    (vertex : Fin (m + 1)) :
    Program ℕ ℕ unaryNatBitEncoding natBitEncoding := by
  refine Fin.cases ?_ (fun j : Fin m => ?_) vertex
  · exact constant unaryNatBitEncoding natBitEncoding 0
  · let left := unaryToBinary
    let offset := constant unaryNatBitEncoding natBitEncoding j.val
    exact SymPlGH.Complexity.Structured.add.comp
      (left.fanout offset)

/-- `shiftedTestIndexProgram` computes `shiftedTestIndex`. -/
@[simp] theorem shiftedTestIndexProgram_run {m : ℕ}
    (vertex : Fin (m + 1)) (leftCount : ℕ) :
    (shiftedTestIndexProgram vertex).run leftCount =
      shiftedTestIndex leftCount vertex := by
  cases vertex using Fin.cases with
  | zero => rfl
  | succ j => simp [shiftedTestIndexProgram, shiftedTestIndex]

/-- One raw test-edge occurrence after the root join. -/
def shiftedTestConstraint {m : ℕ} (leftCount : ℕ)
    (edge : Fin (m + 1) × Fin (m + 1)) : RawConstraint :=
  { label := 0
    scope := [shiftedTestIndex leftCount edge.1,
      shiftedTestIndex leftCount edge.2] }

/-- A standard machine writes one fixed shifted test-edge occurrence. -/
noncomputable def shiftedTestConstraintProgram {m : ℕ}
    (edge : Fin (m + 1) × Fin (m + 1)) :
    Program ℕ RawConstraint
      unaryNatBitEncoding RawConstraint.bitEncoding := by
  let scopes := listFixedPrograms unaryNatBitEncoding
    natBitEncoding
    [shiftedTestIndexProgram edge.1,
      shiftedTestIndexProgram edge.2]
  let label := constant unaryNatBitEncoding natBitEncoding 0
  let fields := label.fanout scopes
  let fieldEncoding := prodBitEncoding natBitEncoding
    (listBitEncoding natBitEncoding)
  refine {
    run := fun count => shiftedTestConstraint count edge
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := fun count => shiftedTestConstraint count edge)
      (raw := fields.outputSize)
    · intro _; rfl
    · intro count
      change fieldEncoding.encode (fields.run count) =
        (RawConstraint.bitEncoding).encode
          (shiftedTestConstraint count edge)
      simp [fields, label, scopes, shiftedTestConstraint]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun count => shiftedTestConstraint count edge)
      (raw := fields.polytime)
    · intro _; rfl
    · intro count
      change fieldEncoding.encode (fields.run count) =
        (RawConstraint.bitEncoding).encode
          (shiftedTestConstraint count edge)
      simp [fields, label, scopes, shiftedTestConstraint]
      rfl

/-- `shiftedTestConstraintProgram` computes `shiftedTestConstraint`. -/
@[simp] theorem shiftedTestConstraintProgram_run {m : ℕ}
    (edge : Fin (m + 1) × Fin (m + 1)) (leftCount : ℕ) :
    (shiftedTestConstraintProgram edge).run leftCount =
      shiftedTestConstraint leftCount edge := rfl

/-- Total raw-code operation computed by the writer. Its intended
source is a positive, validated graph code. -/
def rawRootJoin {m : ℕ}
    (test : List (Fin (m + 1) × Fin (m + 1)))
    (code : RawInstance) : RawInstance :=
  { variableCount := code.variableCount + m
    constraints := code.constraints ++
      test.map (shiftedTestConstraint code.variableCount) }

/-- Complete standard-TM2 writer on raw dimension-witnessed graph
words. The operation is total even on malformed codes. -/
noncomputable def rawRootJoinProgram {m : ℕ}
    (test : List (Fin (m + 1) × Fin (m + 1))) :
    Program RawInstance RawInstance
      RawInstance.complexityBitEncoding
      RawInstance.complexityBitEncoding := by
  let U := unaryNatBitEncoding
  let C := RawConstraint.bitEncoding
  let L := listBitEncoding C
  let F := prodBitEncoding U L
  let count : Program (ℕ × List RawConstraint) ℕ F U :=
    projectFirst U L
  let constraints : Program (ℕ × List RawConstraint)
      (List RawConstraint) F L := projectSecond U L
  let newCount := addUnary.comp
    (count.fanout (constant F U m))
  let testRows := (listFixedPrograms U C
    (test.map shiftedTestConstraintProgram)).comp count
  let newConstraints := (appendFramedList C).comp
    (constraints.fanout testRows)
  let fields := newCount.fanout newConstraints
  refine {
    run := rawRootJoin test
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := rawRootJoin test)
      (raw := fields.outputSize)
    · intro _; rfl
    · intro code
      change F.encode (fields.run code.serialise) =
        RawInstance.complexityBitEncoding.encode
          (rawRootJoin test code)
      simp [fields, newCount, newConstraints, testRows,
        count, constraints, rawRootJoin, List.map_map]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := rawRootJoin test)
      (raw := fields.polytime)
    · intro _; rfl
    · intro code
      change F.encode (fields.run code.serialise) =
        RawInstance.complexityBitEncoding.encode
          (rawRootJoin test code)
      simp [fields, newCount, newConstraints, testRows,
        count, constraints, rawRootJoin, List.map_map]
      rfl

/-- `rawRootJoinProgram` computes `rawRootJoin`. -/
@[simp] theorem rawRootJoinProgram_run {m : ℕ}
    (test : List (Fin (m + 1) × Fin (m + 1)))
    (code : RawInstance) :
    (rawRootJoinProgram test).run code = rawRootJoin test code := rfl

private theorem shiftedTestIndex_lt {m : ℕ}
    {leftCount : ℕ} (hpositive : 0 < leftCount)
    (vertex : Fin (m + 1)) :
    shiftedTestIndex leftCount vertex < leftCount + m := by
  cases vertex using Fin.cases with
  | zero => simp [shiftedTestIndex]; omega
  | succ j =>
      change leftCount + j.val < leftCount + m
      exact Nat.add_lt_add_left j.isLt _

/-- The total raw writer returns a checked graph when its left input
has at least one vertex. -/
theorem rawRootJoin_wellFormed {m : ℕ}
    (test : List (Fin (m + 1) × Fin (m + 1)))
    (code : Code) (hpositive : 0 < code.val.variableCount) :
    (rawRootJoin test code.val).WellFormed binaryFamily := by
  constructor
  intro item hitem
  change item ∈ code.val.constraints ++
    test.map (shiftedTestConstraint code.val.variableCount) at hitem
  rcases List.mem_append.mp hitem with hleft | hright
  · have hsource := code.prop.constraintWellFormed item hleft
    refine ⟨hsource.label_lt, hsource.scopeLength, ?_⟩
    intro value hvalue
    exact lt_of_lt_of_le (hsource.variables_lt value hvalue)
      (Nat.le_add_right _ _)
  · obtain ⟨edge, _hedge, rfl⟩ := List.mem_map.mp hright
    refine ⟨by simp [binaryFamily, shiftedTestConstraint],
      by simp [binaryFamily, shiftedTestConstraint], ?_⟩
    intro value hvalue
    simp only [shiftedTestConstraint, List.mem_cons,
      List.not_mem_nil, or_false] at hvalue
    rcases hvalue with hfirst | hsecond
    · subst value
      exact shiftedTestIndex_lt hpositive edge.1
    · subst value
      exact shiftedTestIndex_lt hpositive edge.2

/-- Public checked graph inputs with a named root vertex `0`.
The positivity proof carries no encoded bytes. -/
abbrev PositiveCode :=
  { code : Code // 0 < code.val.variableCount }

/-- The bit encoding of `PositiveCode`. -/
noncomputable def positiveBitEncoding : BitEncoding PositiveCode :=
  BitEncoding.restrict bitEncoding
    (fun code : Code => 0 < code.val.variableCount)

/-- The fixed rooted join as a public checked graph code. -/
def rootJoinCode {m : ℕ}
    (test : List (Fin (m + 1) × Fin (m + 1)))
    (input : PositiveCode) : Code :=
  ⟨rawRootJoin test input.val.val,
    rawRootJoin_wellFormed test input.val input.prop⟩

/-- The root join code is the raw root join of the test and the input. -/
@[simp] theorem rootJoinCode_raw {m : ℕ}
    (test : List (Fin (m + 1) × Fin (m + 1)))
    (input : PositiveCode) :
    (rootJoinCode test input).val =
      rawRootJoin test input.val.val := rfl

/-- The same raw standard machine implements the public rooted join,
because both validation and positivity proofs are erased exactly. -/
noncomputable def rootJoinCodeProgram {m : ℕ}
    (test : List (Fin (m + 1) × Fin (m + 1))) :
    Program PositiveCode Code positiveBitEncoding bitEncoding := by
  let raw := rawRootJoinProgram test
  have hpoly : PolytimeComputable positiveBitEncoding
      bitEncoding (rootJoinCode test) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : PositiveCode => input.val.val)
      (function := rootJoinCode test)
      (raw := raw.polytime)
    · intro input; rfl
    · intro input; rfl
  exact Program.ofPolytime positiveBitEncoding bitEncoding
    (rootJoinCode test) hpoly

/-- `rootJoinCodeProgram` computes `rootJoinCode`. -/
@[simp] theorem rootJoinCodeProgram_run {m : ℕ}
    (test : List (Fin (m + 1) × Fin (m + 1)))
    (input : PositiveCode) :
    (rootJoinCodeProgram test).run input =
      rootJoinCode test input := rfl

/-- Reindex a positive public graph's ordered edge list by the
definitionally rooted vertex type `Fin ((count - 1) + 1)`. -/
def positiveEdges (input : PositiveCode) :
    List (Fin ((input.val.val.variableCount - 1) + 1) ×
      Fin ((input.val.val.variableCount - 1) + 1)) := by
  have hcount : input.val.val.variableCount - 1 + 1 =
      input.val.val.variableCount := Nat.sub_add_cancel input.prop
  exact (edgesOfCode input.val).map fun edge =>
    (Fin.cast hcount.symm edge.1, Fin.cast hcount.symm edge.2)

/-- There is one positive edge per constraint. -/
@[simp] theorem positiveEdges_length (input : PositiveCode) :
    (positiveEdges input).length =
      input.val.val.constraints.length := by
  simp [positiveEdges]

/-- The code emitted by the raw writer is exactly the semantic
rooted edge-list join, with all declared isolated vertices retained. -/
theorem rootJoinCode_eq_ofEdges {m : ℕ}
    (test : List (Fin (m + 1) × Fin (m + 1)))
    (input : PositiveCode) :
    rootJoinCode test input =
      ofEdges (((input.val.val.variableCount - 1) + 1) + m)
        (rootJoinEdges (positiveEdges input) test) := by
  apply Subtype.ext
  apply RawInstance.ext
  · simp [rootJoinCode, rawRootJoin, ofEdges]
    omega
  · have hsource := congrArg
      (fun code : Code => code.val.constraints)
      (ofEdges_edgesOfCode input.val)
    have hleft : input.val.val.constraints =
        (edgesOfCode input.val).map (fun edge =>
          ({ label := 0, scope := [edge.1.val, edge.2.val] } :
            RawConstraint)) := by
      simpa [ofEdges] using hsource.symm
    have hcount : input.val.val.variableCount - 1 + 1 =
        input.val.val.variableCount := Nat.sub_add_cancel input.prop
    have hright (vertex : Fin (m + 1)) :
        shiftedTestIndex input.val.val.variableCount vertex =
          (rightRootVertex (input.val.val.variableCount - 1) m
            vertex).val := by
      cases vertex using Fin.cases with
      | zero => rfl
      | succ j =>
          simp [shiftedTestIndex, rightRootVertex, hcount]
    change input.val.val.constraints ++
        test.map (shiftedTestConstraint input.val.val.variableCount) =
      (rootJoinEdges (positiveEdges input) test).map
        (fun edge =>
          ({ label := 0, scope := [edge.1.val, edge.2.val] } :
            RawConstraint))
    rw [rootJoinEdges, List.map_append]
    apply congrArg₂ List.append
    · rw [hleft]
      simp [positiveEdges, List.map_map, Function.comp_def]
    · simp [List.map_map, shiftedTestConstraint,
        Function.comp_def, hright]

/-- Rebuilding the positive input from its reindexed edges gives the
original checked public word. -/
theorem ofEdges_positiveEdges (input : PositiveCode) :
    ofEdges (input.val.val.variableCount - 1 + 1)
      (positiveEdges input) = input.val := by
  have hcount : input.val.val.variableCount - 1 + 1 =
      input.val.val.variableCount := Nat.sub_add_cancel input.prop
  apply Subtype.ext
  apply RawInstance.ext
  · exact hcount
  · have hsource := congrArg
      (fun code : Code => code.val.constraints)
      (ofEdges_edgesOfCode input.val)
    simpa [ofEdges, positiveEdges, List.map_map,
      Function.comp_def] using hsource

end SymPlGH.Problem.GraphMatrix
