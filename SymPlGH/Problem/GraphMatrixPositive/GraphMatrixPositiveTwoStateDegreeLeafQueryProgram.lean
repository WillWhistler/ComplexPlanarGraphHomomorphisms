module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateDegreeLeafEquation
public import SymPlGH.Problem.GraphMatrix.GraphMatrixParallelEdgeQueryProgram
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedPairProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteEndpointProgram
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.OfPolytime
public import Mathlib.Tactic

/-!
# Checked degree-weighted leaf graph printer

The physical writer reads the ordered scope row of the checked source,
flattens each two-port scope to its two endpoint occurrences, repeats
each endpoint `t` times, and numbers the resulting private leaves in
that order. It also prints `k` copies of every original edge.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram := natBitEncoding
abbrev GraphMatrixPositiveTwoStateDegreeLeafQueryProgram.U := unaryNatBitEncoding
open GraphMatrixPositiveTwoStateDegreeLeafQueryProgram
abbrev GraphMatrixPositiveTwoStateDegreeLeafQueryProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixPositiveTwoStateDegreeLeafQueryProgram.CList := listBitEncoding C
abbrev GraphMatrixPositiveTwoStateDegreeLeafQueryProgram.NList := listBitEncoding N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram
abbrev GraphMatrixPositiveTwoStateDegreeLeafQueryProgram.Fields := prodBitEncoding U CList
abbrev GraphMatrixPositiveTwoStateDegreeLeafQueryProgram.RawSource := RawInstance.complexityBitEncoding
abbrev GraphMatrixPositiveTwoStateDegreeLeafQueryProgram.Widths := prodBitEncoding U U
abbrev GraphMatrixPositiveTwoStateDegreeLeafQueryProgram.RawInput := prodBitEncoding RawSource Widths

/-- Raw endpoint occurrences in stored-edge and port order. -/
def rawTwoStateHalfEdgeParents (raw : RawInstance) : List ℕ :=
  raw.constraints.flatMap fun constraint => constraint.scope

/-- Physical extraction of all endpoint occurrences. Short raw scopes
remain total; checked source scopes have exactly two entries. -/
noncomputable def rawTwoStateHalfEdgeParentsProgram :
    Program RawInstance (List ℕ) RawSource NList :=
  (flattenFramedList N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram).comp
    ((mapFramedList RawConstraint.scopeProgram).comp
      rawConstraintsProgram)

/-- `rawTwoStateHalfEdgeParentsProgram` computes `rawTwoStateHalfEdgeParents`. -/
@[simp] theorem rawTwoStateHalfEdgeParentsProgram_run
    (raw : RawInstance) :
    rawTwoStateHalfEdgeParentsProgram.run raw =
      rawTwoStateHalfEdgeParents raw := by
  change (raw.constraints.map RawConstraint.scopeProgram.run).flatten =
    (raw.constraints.map fun constraint => constraint.scope).flatten
  rfl

/-- Every raw endpoint occurrence has `t` private leaves. -/
def rawTwoStateDegreeLeafParents (raw : RawInstance)
    (t : ℕ) : List ℕ :=
  (rawTwoStateHalfEdgeParents raw).flatMap fun vertex =>
    List.replicate t vertex

/-- Source-paid physical parent list in occurrence-major order. -/
noncomputable def rawTwoStateDegreeLeafParentsProgram :
    Program (RawInstance × ℕ) (List ℕ)
      (prodBitEncoding RawSource U) NList := by
  let raw := projectFirst RawSource U
  let t := projectSecond RawSource U
  let parents := rawTwoStateHalfEdgeParentsProgram.comp raw
  let copies := unaryRange.comp t
  exact (mapFramedList (projectFirst N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram)).comp
    ((cartesianFramedList N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram).comp (parents.fanout copies))

/-- `rawTwoStateDegreeLeafParentsProgram` computes `rawTwoStateDegreeLeafParents`. -/
@[simp] theorem rawTwoStateDegreeLeafParentsProgram_run
    (raw : RawInstance) (t : ℕ) :
    rawTwoStateDegreeLeafParentsProgram.run (raw, t) =
      rawTwoStateDegreeLeafParents raw t := by
  simp [rawTwoStateDegreeLeafParentsProgram,
    rawTwoStateDegreeLeafParents,
    List.flatMap_def, List.map_map, Function.comp_def]

/-- One raw leaf edge from the unary old-vertex count, generated
zero-based leaf index, and numeric parent. -/
def rawTwoStateDegreeLeafConstraint
    (n index parent : ℕ) : RawConstraint :=
  { label := 0, scope := [parent, n + index] }

/-- The polynomial-time program sending `(n, (index, parent))` to `rawTwoStateDegreeLeafConstraint
    n index parent`. -/
noncomputable def rawTwoStateDegreeLeafConstraintProgram :
    Program (ℕ × (ℕ × ℕ)) RawConstraint
      (prodBitEncoding U (prodBitEncoding N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram)) C := by
  let metadata := projectFirst U (prodBitEncoding N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram)
  let indexParent := projectSecond U (prodBitEncoding N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram)
  let index := (projectFirst N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram).comp indexParent
  let parent := (projectSecond N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram).comp indexParent
  let tip := add.comp ((unaryToBinary.comp metadata).fanout index)
  exact rawEqualityEdgeProgram.comp (parent.fanout tip)

/-- `rawTwoStateDegreeLeafConstraintProgram` computes `rawTwoStateDegreeLeafConstraint`. -/
@[simp] theorem rawTwoStateDegreeLeafConstraintProgram_run
    (n index parent : ℕ) :
    rawTwoStateDegreeLeafConstraintProgram.run
      (n, (index, parent)) =
      rawTwoStateDegreeLeafConstraint n index parent := by
  simp [rawTwoStateDegreeLeafConstraintProgram,
    rawTwoStateDegreeLeafConstraint]

/-- Total leaf constraint row, numbered by physical parent position. -/
def rawTwoStateDegreeLeafConstraintRow
    (n : ℕ) (parents : List ℕ) : List RawConstraint :=
  parents.mapIdx fun index parent =>
    rawTwoStateDegreeLeafConstraint n index parent

/-- The polynomial-time program sending `(n, parents)` to `rawTwoStateDegreeLeafConstraintRow n
    parents`. -/
noncomputable def rawTwoStateDegreeLeafConstraintRowProgram :
    Program (ℕ × List ℕ) (List RawConstraint)
      (prodBitEncoding U NList) CList :=
  (retainedWordRow rawTwoStateDegreeLeafConstraintProgram).comp
    ((Program.identity U).parallel
      (enumerateFramedList N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram))

/-- `rawTwoStateDegreeLeafConstraintRowProgram` computes `rawTwoStateDegreeLeafConstraintRow`. -/
@[simp] theorem rawTwoStateDegreeLeafConstraintRowProgram_run
    (n : ℕ) (parents : List ℕ) :
    rawTwoStateDegreeLeafConstraintRowProgram.run
      (n, parents) =
      rawTwoStateDegreeLeafConstraintRow n parents := by
  simp only [rawTwoStateDegreeLeafConstraintRowProgram,
    Program.comp_run, Program.parallel_run,
    Program.identity_run, enumerateFramedList_run,
    retainedWordRow_run, List.mapIdx_eq_ofFn,
    List.map_ofFn]
  simp only [rawTwoStateDegreeLeafConstraintRow,
    List.mapIdx_eq_ofFn]
  congr 1
  funext index
  simp

/-- The total raw output fields of a degree-leaf sample. -/
def rawTwoStateDegreeLeafFields (raw : RawInstance)
    (k t : ℕ) : ℕ × List RawConstraint :=
  let parents := rawTwoStateDegreeLeafParents raw t
  (raw.variableCount + parents.length,
    rawParallelEdgeCopies raw.constraints k ++
      rawTwoStateDegreeLeafConstraintRow raw.variableCount parents)

/-- Standard-TM2 raw witness for the complete query word. -/
noncomputable def rawTwoStateDegreeLeafFieldsProgram :
    Program (RawInstance × (ℕ × ℕ))
      (ℕ × List RawConstraint) RawInput Fields := by
  let source := projectFirst RawSource Widths
  let widths := projectSecond RawSource Widths
  let copies := (projectFirst U U).comp widths
  let leaves := (projectSecond U U).comp widths
  let old := rawParallelEdgeFieldsProgram.comp
    (source.fanout copies)
  let n := (projectFirst U CList).comp old
  let oldEdges := (projectSecond U CList).comp old
  let parents := rawTwoStateDegreeLeafParentsProgram.comp
    (source.fanout leaves)
  let parentCount := (framedListLengthUnary N_graphMatrixPositiveTwoStateDegreeLeafQueryProgram).comp parents
  let newCount := addUnary.comp (n.fanout parentCount)
  let leafEdges := rawTwoStateDegreeLeafConstraintRowProgram.comp
    (n.fanout parents)
  let allEdges := (appendFramedList C).comp
    (oldEdges.fanout leafEdges)
  exact newCount.fanout allEdges

/-- `rawTwoStateDegreeLeafFieldsProgram` computes `rawTwoStateDegreeLeafFields`. -/
@[simp] theorem rawTwoStateDegreeLeafFieldsProgram_run
    (raw : RawInstance) (k t : ℕ) :
    rawTwoStateDegreeLeafFieldsProgram.run
      (raw, (k, t)) =
      rawTwoStateDegreeLeafFields raw k t := by
  simp [rawTwoStateDegreeLeafFieldsProgram,
    rawTwoStateDegreeLeafFields]

private theorem source_constraints_eq_edge_rows (source : Code) :
    source.val.constraints =
      (edgesOfCode source).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          RawConstraint) := by
  have h := congrArg (fun code : Code => code.val.constraints)
    (ofEdges_edgesOfCode source)
  simpa [ofEdges] using h.symm

private theorem rawTwoStateHalfEdgeParents_checked
    (source : Code) :
    rawTwoStateHalfEdgeParents source.val =
      (twoStateHalfEdgeParents (edgesOfCode source)).map
        Fin.val := by
  rw [rawTwoStateHalfEdgeParents,
    source_constraints_eq_edge_rows]
  simp only [twoStateHalfEdgeParents, List.flatMap_def,
    List.map_map]
  rw [List.map_flatten]
  simp only [List.map_map]
  congr 1

private theorem rawTwoStateDegreeLeafParents_checked
    (source : Code) (t : ℕ) :
    rawTwoStateDegreeLeafParents source.val t =
      (twoStateDegreeLeafParents (edgesOfCode source) t).map
        Fin.val := by
  rw [rawTwoStateDegreeLeafParents,
    rawTwoStateHalfEdgeParents_checked]
  simp only [twoStateDegreeLeafParents, List.flatMap_def,
    List.map_map]
  rw [List.map_flatten]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro vertex _
  simp

private theorem rawTwoStateDegreeLeafConstraintRow_checked
    {n : ℕ} (parents : List (Fin n)) :
    rawTwoStateDegreeLeafConstraintRow n (parents.map Fin.val) =
      (List.ofFn fun index : Fin parents.length =>
        (Fin.castAdd parents.length parents[index],
          Fin.natAdd n index)).map
          fun edge =>
            ({ label := 0,
               scope := [edge.1.val, edge.2.val] } :
              RawConstraint) := by
  simp [rawTwoStateDegreeLeafConstraintRow,
    List.mapIdx_eq_ofFn, List.map_ofFn,
    rawTwoStateDegreeLeafConstraint]
  funext index
  rfl

/-- The physical fields exactly match the checked graph query. -/
theorem rawTwoStateDegreeLeafFieldsProgram_eq_semantic
    (source : Code) (k t : ℕ) :
    rawTwoStateDegreeLeafFieldsProgram.run
      (source.val, (k, t)) =
      (twoStateDegreeLeafCode source k t).val.serialise := by
  rw [rawTwoStateDegreeLeafFieldsProgram_run]
  unfold rawTwoStateDegreeLeafFields
  rw [rawTwoStateDegreeLeafParents_checked,
    source_constraints_eq_edge_rows]
  dsimp only [twoStateDegreeLeafCode, ofEdges,
    RawInstance.serialise]
  simp only [List.length_map]
  simp only [twoStateDegreeLeafEdges, List.map_append,
    List.map_map]
  simp only [rawParallelEdgeCopies, parallelEdgeCopies,
    List.flatMap_def, List.map_flatten, List.map_map]
  rw [rawTwoStateDegreeLeafConstraintRow_checked]
  simp [Function.comp_def]

/-- Checked standard-TM2 query printer, with both counts unary. -/
noncomputable def twoStateDegreeLeafQueryProgram :
    Program (Code × (ℕ × ℕ)) Code
      (prodBitEncoding bitEncoding Widths) bitEncoding := by
  have hpoly : PolytimeComputable
      (prodBitEncoding bitEncoding Widths) bitEncoding
      (fun input : Code × (ℕ × ℕ) =>
        twoStateDegreeLeafCode input.1 input.2.1 input.2.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : Code × (ℕ × ℕ) =>
        (input.1.val, input.2))
      (function := fun input : Code × (ℕ × ℕ) =>
        twoStateDegreeLeafCode input.1 input.2.1 input.2.2)
      (raw := rawTwoStateDegreeLeafFieldsProgram.polytime)
    · intro _; rfl
    · rintro ⟨source, k, t⟩
      change Fields.encode
        (rawTwoStateDegreeLeafFieldsProgram.run
          (source.val, (k, t))) =
        Fields.encode
          (twoStateDegreeLeafCode source k t).val.serialise
      rw [rawTwoStateDegreeLeafFieldsProgram_eq_semantic]
  exact Program.ofPolytime _ _ _ hpoly

/-- `twoStateDegreeLeafQueryProgram` computes `twoStateDegreeLeafCode`. -/
@[simp] theorem twoStateDegreeLeafQueryProgram_run
    (source : Code) (k t : ℕ) :
    twoStateDegreeLeafQueryProgram.run
      (source, (k, t)) =
      twoStateDegreeLeafCode source k t := rfl

end SymPlGH.Problem.GraphMatrix
