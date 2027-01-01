module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedRowProgram
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Source-paid complete equality-edge candidates

The physically printed copied-root row supplies every variable
position. A framed Cartesian square enumerates all ordered pairs;
the checked binary-natural equality machine retains pairs whose
root labels agree. A final mapped writer prints their public binary
constraint records. The count is at most the square of the copied
row length, and all loops and symmetric pairs are intentional.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixTwoEquivThickenedPairProgram := natBitEncoding
abbrev L_graphMatrixTwoEquivThickenedPairProgram := listBitEncoding N_graphMatrixTwoEquivThickenedPairProgram
abbrev GraphMatrixTwoEquivThickenedPairProgram.Pair := prodBitEncoding N_graphMatrixTwoEquivThickenedPairProgram N_graphMatrixTwoEquivThickenedPairProgram
open GraphMatrixTwoEquivThickenedPairProgram
abbrev GraphMatrixTwoEquivThickenedPairProgram.Double := prodBitEncoding Pair Pair

/-- Compare only the root labels of two indexed copied variables. -/
noncomputable def sameRootIndexedPairProgram :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) Bool
      Double boolBitEncoding := by
  let left := (projectSecond N_graphMatrixTwoEquivThickenedPairProgram N_graphMatrixTwoEquivThickenedPairProgram).comp (projectFirst Pair Pair)
  let right := (projectSecond N_graphMatrixTwoEquivThickenedPairProgram N_graphMatrixTwoEquivThickenedPairProgram).comp (projectSecond Pair Pair)
  exact equal.comp (left.fanout right)

/-- The program decides whether the two indexed vertices have the same root. -/
@[simp] theorem sameRootIndexedPairProgram_run
    (pair : (ℕ × ℕ) × (ℕ × ℕ)) :
    sameRootIndexedPairProgram.run pair =
      decide (pair.1.2 = pair.2.2) := by
  simp [sameRootIndexedPairProgram]

/-- All ordered copied-variable pairs with equal physical root
labels, in left-major order. -/
noncomputable def sameRootIndexedPairsProgram (t : ℕ) :
    Program (List ℕ)
      (List ((ℕ × ℕ) × (ℕ × ℕ))) L_graphMatrixTwoEquivThickenedPairProgram
      (listBitEncoding Double) := by
  let rows := indexedRepeatedRootsProgram t
  let candidates := (cartesianFramedList Pair Pair).comp
    (rows.fanout rows)
  exact (filterFramedList sameRootIndexedPairProgram).comp
    candidates

/-- The program lists the indexed pairs with the same root. -/
@[simp] theorem sameRootIndexedPairsProgram_run
    (t : ℕ) (roots : List ℕ) :
    (sameRootIndexedPairsProgram t).run roots =
      (((indexedRepeatedRootsProgram t).run roots).flatMap
        fun left =>
          ((indexedRepeatedRootsProgram t).run roots).map
            fun right => (left, right)).filter
        (fun pair => decide (pair.1.2 = pair.2.2)) := by
  have hpredicate : sameRootIndexedPairProgram.run =
      (fun pair : (ℕ × ℕ) × (ℕ × ℕ) =>
        decide (pair.1.2 = pair.2.2)) := by
    funext pair
    exact sameRootIndexedPairProgram_run pair
  simp [sameRootIndexedPairsProgram, hpredicate,
    List.flatMap_def]

/-- Erase the already-tested root labels, retaining both numeric
copied-variable positions. -/
noncomputable def indexedPairPositionsProgram :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) (ℕ × ℕ)
      Double Pair := by
  let first := (projectFirst N_graphMatrixTwoEquivThickenedPairProgram N_graphMatrixTwoEquivThickenedPairProgram).comp
    (projectFirst Pair Pair)
  let second := (projectFirst N_graphMatrixTwoEquivThickenedPairProgram N_graphMatrixTwoEquivThickenedPairProgram).comp
    (projectSecond Pair Pair)
  exact first.fanout second

/-- The program returns the positions of the two indexed vertices. -/
@[simp] theorem indexedPairPositionsProgram_run
    (pair : (ℕ × ℕ) × (ℕ × ℕ)) :
    indexedPairPositionsProgram.run pair =
      (pair.1.1, pair.2.1) := rfl

/-- One numeric ordered pair becomes one label-zero binary graph
constraint, with no source endpoint discarded. -/
noncomputable def rawEqualityEdgeProgram :
    Program (ℕ × ℕ) RawConstraint Pair
      RawConstraint.bitEncoding := by
  let first : Program (ℕ × ℕ) ℕ Pair N_graphMatrixTwoEquivThickenedPairProgram :=
    projectFirst N_graphMatrixTwoEquivThickenedPairProgram N_graphMatrixTwoEquivThickenedPairProgram
  let second : Program (ℕ × ℕ) ℕ Pair N_graphMatrixTwoEquivThickenedPairProgram :=
    projectSecond N_graphMatrixTwoEquivThickenedPairProgram N_graphMatrixTwoEquivThickenedPairProgram
  let scope := listFixedPrograms Pair N_graphMatrixTwoEquivThickenedPairProgram [first, second]
  let zero := constant Pair N_graphMatrixTwoEquivThickenedPairProgram 0
  let fields := zero.fanout scope
  let edge : ℕ × ℕ → RawConstraint := fun pair =>
    { label := 0, scope := [pair.1, pair.2] }
  refine {
    run := edge
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := id) (function := edge)
      (raw := fields.outputSize)
    · intro _; rfl
    · intro pair
      change (prodBitEncoding N_graphMatrixTwoEquivThickenedPairProgram L_graphMatrixTwoEquivThickenedPairProgram).encode (fields.run pair) =
        RawConstraint.bitEncoding.encode (edge pair)
      simp [fields, scope, zero, first, second, edge]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := edge)
      (raw := fields.polytime)
    · intro _; rfl
    · intro pair
      change (prodBitEncoding N_graphMatrixTwoEquivThickenedPairProgram L_graphMatrixTwoEquivThickenedPairProgram).encode (fields.run pair) =
        RawConstraint.bitEncoding.encode (edge pair)
      simp [fields, scope, zero, first, second, edge]
      rfl

/-- The equality edge of a pair is the label-zero constraint on the pair. -/
@[simp] theorem rawEqualityEdgeProgram_run (u v : ℕ) :
    rawEqualityEdgeProgram.run (u, v) =
      ({ label := 0, scope := [u, v] } : RawConstraint) := rfl

/-- Complete equality-edge row from one root-label list, as a
standard-TM2 composition of Cartesian product, filtering and map. -/
noncomputable def rawSameRootEdgesProgram (t : ℕ) :
    Program (List ℕ) (List RawConstraint) L_graphMatrixTwoEquivThickenedPairProgram
      (listBitEncoding RawConstraint.bitEncoding) :=
  (mapFramedList rawEqualityEdgeProgram).comp
    ((mapFramedList indexedPairPositionsProgram).comp
      (sameRootIndexedPairsProgram t))

/-- The program lists the edges between vertices with the same root. -/
@[simp] theorem rawSameRootEdgesProgram_run
    (t : ℕ) (roots : List ℕ) :
    (rawSameRootEdgesProgram t).run roots =
      ((sameRootIndexedPairsProgram t).run roots).map
        (fun pair : (ℕ × ℕ) × (ℕ × ℕ) =>
          { label := 0, scope := [pair.1.1, pair.2.1] }) := by
  simp [rawSameRootEdgesProgram, List.map_map]

end SymPlGH.Problem.GraphMatrix
