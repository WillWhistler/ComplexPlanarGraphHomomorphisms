module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParitySemantics
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Standard-machine construction of numeric incidence rows

Two nested retained-row hosts enumerate target vertices and then map
one numeric endpoint table to each vertex's Boolean incidence row.
The finite-control XOR combines the two endpoint comparisons, so loop
edges cancel at the bit level. Every output coefficient row has the
physical edge-list length.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericIncidenceParityRowsMachine.edgeEncoding : BitEncoding (ℕ × ℕ) :=
  prodBitEncoding natBitEncoding natBitEncoding
open NumericIncidenceParityRowsMachine

abbrev NumericIncidenceParityRowsMachine.rowEncoding : BitEncoding BoolParityRow :=
  prodBitEncoding (listBitEncoding boolBitEncoding) boolBitEncoding

abbrev NumericIncidenceParityRowsMachine.graphInputEncoding :
    BitEncoding (List Bool × List (ℕ × ℕ)) :=
  prodBitEncoding (listBitEncoding boolBitEncoding)
    (listBitEncoding edgeEncoding)

noncomputable def boolXorProgram :
    Program (Bool × Bool) Bool
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding :=
  ofFiniteDomain _ _ (fun bits => bits.1 ^^ bits.2)

/-- One endpoint pair contributes one parity coefficient at a vertex. -/
noncomputable def numericIncidenceBitProgram :
    Program (ℕ × (ℕ × ℕ)) Bool
      (prodBitEncoding natBitEncoding edgeEncoding)
      boolBitEncoding := by
  let N := natBitEncoding
  let E := edgeEncoding
  let vertex := projectFirst N E
  let endpoints := projectSecond N E
  let source := (projectFirst N N).comp endpoints
  let target := (projectSecond N N).comp endpoints
  exact (boolXorProgram.comp
    ((equal.comp (source.fanout vertex)).fanout
      (equal.comp (target.fanout vertex)))).transport
        (fun input => numericIncidenceBit input.1 input.2)
        (by
          rintro ⟨vertexNumber, ⟨left, right⟩⟩
          simp [numericIncidenceBit, boolXorProgram,
            vertex, endpoints, source, target])

@[simp] theorem numericIncidenceBitProgram_run
    (vertex : ℕ) (edge : ℕ × ℕ) :
    numericIncidenceBitProgram.run (vertex, edge) =
      numericIncidenceBit vertex edge := rfl

noncomputable def numericIncidenceRowProgram :
    Program (List (ℕ × ℕ) × (ℕ × Bool)) BoolParityRow
      (prodBitEncoding (listBitEncoding edgeEncoding)
        (prodBitEncoding natBitEncoding boolBitEncoding))
      rowEncoding := by
  let edgeList := listBitEncoding edgeEncoding
  let indexedBit := prodBitEncoding natBitEncoding boolBitEncoding
  let edges := projectFirst edgeList indexedBit
  let numbered := projectSecond edgeList indexedBit
  let vertex := (projectFirst natBitEncoding boolBitEncoding).comp numbered
  let target := (projectSecond natBitEncoding boolBitEncoding).comp numbered
  let coeffs := (retainedWordRow numericIncidenceBitProgram).comp
    (vertex.fanout edges)
  exact (coeffs.fanout target).transport
    (fun input => numericIncidenceRow input.1 input.2.1 input.2.2)
    (by
      rintro ⟨edgeTable, vertexNumber, parityBit⟩
      simp [numericIncidenceRow, coeffs, vertex, target,
        edges, numbered])

@[simp] theorem numericIncidenceRowProgram_run
    (edges : List (ℕ × ℕ)) (vertex : ℕ) (target : Bool) :
    numericIncidenceRowProgram.run (edges, (vertex, target)) =
      numericIncidenceRow edges vertex target := rfl

/-- A standard two-tape polynomial-time program prints all numeric
vertex-incidence equations from framed target and endpoint rows. -/
noncomputable def numericIncidenceRowsProgram :
    Program (List Bool × List (ℕ × ℕ)) (List BoolParityRow)
      graphInputEncoding (listBitEncoding rowEncoding) := by
  let targetList := listBitEncoding boolBitEncoding
  let edgeList := listBitEncoding edgeEncoding
  let targets := projectFirst targetList edgeList
  let edges := projectSecond targetList edgeList
  let indexedTargets := (enumerateFramedList boolBitEncoding).comp targets
  let outer := retainedWordRow numericIncidenceRowProgram
  exact (outer.comp (edges.fanout indexedTargets)).transport
    (fun input => numericIncidenceRows input.1 input.2)
    (by
      rintro ⟨targetTable, edgeTable⟩
      simp [numericIncidenceRows, outer,
        indexedTargets, edges, targets,
        List.mapIdx_eq_ofFn,
        Function.comp_def])

/-- The incidence rows program computes the parity rows of the edges with the given targets. -/
@[simp] theorem numericIncidenceRowsProgram_run
    (targets : List Bool) (edges : List (ℕ × ℕ)) :
    numericIncidenceRowsProgram.run (targets, edges) =
      numericIncidenceRows targets edges := rfl

end SymPlGH.Algorithm.Pfaffian
