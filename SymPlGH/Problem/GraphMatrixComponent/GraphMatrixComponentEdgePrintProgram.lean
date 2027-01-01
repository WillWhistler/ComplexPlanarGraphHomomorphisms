module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentEdgeRankProgram
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.EncodingTransport

/-!
# Source-paid ordered component edge printing

Every raw edge occurrence is read once. If both endpoints occur in
the component-origin list, one new raw binary constraint is printed
with their compact `idxOf` ranks; otherwise that occurrence prints
an empty list. The order and multiplicity of retained occurrences
are unchanged. The client remains total on malformed raw inputs.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev GraphMatrixComponentEdgePrintProgram.O := listBitEncoding natBitEncoding
open GraphMatrixComponentEdgePrintProgram
abbrev GraphMatrixComponentEdgePrintProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixComponentEdgePrintProgram.I := prodBitEncoding O C

/-- Total local edge printer on raw origins and a raw constraint. -/
def rawCompactEdge (origins : List ℕ)
    (edge : RawConstraint) : List RawConstraint :=
  let ranks := (origins.idxOf (edge.scope[0]?.getD 0),
    origins.idxOf (edge.scope[1]?.getD 0))
  if ranks.1 < origins.length && ranks.2 < origins.length then
    [{ label := 0, scope := [ranks.1, ranks.2] }]
  else []

noncomputable def rawRankedConstraintProgram :
    Program (List ℕ × RawConstraint) RawConstraint I C := by
  let N := natBitEncoding
  let P := prodBitEncoding N N
  let first := (projectFirst N N).comp rawEdgeRanksProgram
  let second := (projectSecond N N).comp rawEdgeRanksProgram
  let scope := listFixedPrograms I N [first, second]
  let zero := constant I N 0
  let fields := zero.fanout scope
  let printed : List ℕ × RawConstraint → RawConstraint :=
    fun input =>
      { label := 0,
        scope := [
          (rawEdgeRanksProgram.run input).1,
          (rawEdgeRanksProgram.run input).2] }
  refine {
    run := printed
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := id) (function := printed)
      (raw := fields.outputSize)
    · intro _; rfl
    · intro input
      change (prodBitEncoding N (listBitEncoding N)).encode
          (fields.run input) = C.encode (printed input)
      simp [fields, scope, zero, first, second, printed,
        rawEdgeRanksProgram_run]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := printed)
      (raw := fields.polytime)
    · intro _; rfl
    · intro input
      change (prodBitEncoding N (listBitEncoding N)).encode
          (fields.run input) = C.encode (printed input)
      simp [fields, scope, zero, first, second, printed,
        rawEdgeRanksProgram_run]
      rfl

@[simp] theorem rawRankedConstraintProgram_run
    (origins : List ℕ) (edge : RawConstraint) :
    rawRankedConstraintProgram.run (origins, edge) =
      { label := 0,
        scope := [origins.idxOf (edge.scope[0]?.getD 0),
          origins.idxOf (edge.scope[1]?.getD 0)] } := by
  simp [rawRankedConstraintProgram, rawEdgeRanksProgram_run]

noncomputable def rawCompactEdgeValidProgram :
    Program (List ℕ × RawConstraint) Bool I boolBitEncoding := by
  let N := natBitEncoding
  let P := prodBitEncoding N N
  let origins := projectFirst O C
  let count := (lengthFramedList N).comp origins
  let first := (projectFirst N N).comp rawEdgeRanksProgram
  let second := (projectSecond N N).comp rawEdgeRanksProgram
  let firstValid := lessThan.comp (first.fanout count)
  let secondValid := lessThan.comp (second.fanout count)
  let both : Program (Bool × Bool) Bool
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding :=
    ofFiniteDomain _ _ (fun pair => pair.1 && pair.2)
  exact both.comp (firstValid.fanout secondValid)

@[simp] theorem rawCompactEdgeValidProgram_run
    (origins : List ℕ) (edge : RawConstraint) :
    rawCompactEdgeValidProgram.run (origins, edge) =
      (decide (origins.idxOf (edge.scope[0]?.getD 0) < origins.length) &&
      decide (origins.idxOf (edge.scope[1]?.getD 0) < origins.length)) := rfl

/-- One retained-row entry prints zero or one reindexed raw edge. -/
noncomputable def rawCompactEdgeProgram :
    Program (List ℕ × RawConstraint) (List RawConstraint)
      I (listBitEncoding C) := by
  let present := (singletonFramedList C).comp
    rawRankedConstraintProgram
  let absent := constant I (listBitEncoding C) []
  exact ((selectByBool (listBitEncoding C)).comp
    (rawCompactEdgeValidProgram.fanout
      (present.fanout absent))).transport
        (fun input => rawCompactEdge input.1 input.2)
        (by
          rintro ⟨origins, edge⟩
          by_cases hfirst : origins.idxOf
              (edge.scope[0]?.getD 0) < origins.length <;>
            by_cases hsecond : origins.idxOf
              (edge.scope[1]?.getD 0) < origins.length <;>
            simp [rawCompactEdge, present, absent,
              rawCompactEdgeValidProgram_run,
              rawRankedConstraintProgram_run, hfirst, hsecond])

/-- `rawCompactEdgeProgram` computes `rawCompactEdge`. -/
@[simp] theorem rawCompactEdgeProgram_run
    (origins : List ℕ) (edge : RawConstraint) :
    rawCompactEdgeProgram.run (origins, edge) =
      rawCompactEdge origins edge := rfl

/-- Print all retained occurrences in original order, with a shared
physical origin list. The output row is source-paid by the retained
row and flatten hosts. -/
noncomputable def rawCompactEdgesProgram :
    Program (List ℕ × List RawConstraint) (List RawConstraint)
      (prodBitEncoding O (listBitEncoding C))
      (listBitEncoding C) :=
  (flattenFramedList C).comp
    (retainedWordRow rawCompactEdgeProgram)

/-- The program renames every edge to compact coordinates and concatenates the results. -/
@[simp] theorem rawCompactEdgesProgram_run
    (origins : List ℕ) (edges : List RawConstraint) :
    rawCompactEdgesProgram.run (origins, edges) =
      (edges.map (rawCompactEdge origins)).flatten := rfl

end SymPlGH.Problem.GraphMatrix
