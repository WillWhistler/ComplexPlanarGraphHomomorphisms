module

public import SymPlGH.Complexity.Structured.BooleanPhaseTable
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Indexed Boolean phase tables

This is a variable-size, physical input format. The assignment is a
framed bit list, the unary coefficients are a framed list of binary
`Fin 4` tags, and each pair coefficient is an indexed record
`((i,j),b)` in a third framed list. The natural indices are encoded in
binary. An upper-triangular matrix can be supplied by giving precisely
one such record for each `i < j < n` in any fixed order. The machine
uses two standard indexed-list lookups per pair record; it does not
trust a numeric `n` as payment for generating a hidden quadratic table.

The programs are total on malformed lengths and indices: a missing
assignment bit is false and a missing unary coefficient is zero.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- One physically supplied pair coefficient with two binary indices. -/
abbrev IndexedBooleanPairRow := (ℕ × ℕ) × Bool

/-- Self-delimiting encoding of a pair's two indices and one bit. -/
abbrev indexedBooleanPairRowEncoding :
    BitEncoding IndexedBooleanPairRow :=
  prodBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)
    boolBitEncoding

/-- The compact indexed-table input is physically framed in all three
components. -/
abbrev indexedBooleanPhaseInputEncoding :
    BitEncoding
      ((List Bool × List (Fin 4)) ×
        List IndexedBooleanPairRow) :=
  prodBitEncoding
    (prodBitEncoding
      (listBitEncoding boolBitEncoding)
      (listBitEncoding phase4BitEncoding))
    (listBitEncoding indexedBooleanPairRowEncoding)

/-- The exact semantic row constructed from an indexed pair record. -/
def indexedBooleanPairRow
    (assignment : List Bool)
    (entry : IndexedBooleanPairRow) :
    BooleanPairPhaseRow :=
  ((assignment[entry.1.1]?.getD false,
    assignment[entry.1.2]?.getD false), entry.2)

/-- Costed construction of one pair row using two framed-list lookups. -/
noncomputable def indexedBooleanPairEntryProgram :
    Program
      (List Bool × IndexedBooleanPairRow)
      BooleanPairPhaseRow
      (prodBitEncoding
        (listBitEncoding boolBitEncoding)
        indexedBooleanPairRowEncoding)
      pairPhaseRowEncoding := by
  let X := listBitEncoding boolBitEncoding
  let N := natBitEncoding
  let P := prodBitEncoding N N
  let E := indexedBooleanPairRowEncoding
  let I := prodBitEncoding X E
  let assignment : Program (List Bool × IndexedBooleanPairRow)
      (List Bool) I X := projectFirst X E
  let entry : Program (List Bool × IndexedBooleanPairRow)
      IndexedBooleanPairRow I E := projectSecond X E
  let indices : Program (List Bool × IndexedBooleanPairRow)
      (ℕ × ℕ) I P :=
    (projectFirst P boolBitEncoding).comp entry
  let firstIndex : Program (List Bool × IndexedBooleanPairRow)
      ℕ I N := (projectFirst N N).comp indices
  let secondIndex : Program (List Bool × IndexedBooleanPairRow)
      ℕ I N := (projectSecond N N).comp indices
  let lookup : Program (ℕ × List Bool) Bool
      (prodBitEncoding N X) boolBitEncoding :=
    selectFramedListGetD boolBitEncoding false
  let firstBit := lookup.comp (firstIndex.fanout assignment)
  let secondBit := lookup.comp (secondIndex.fanout assignment)
  let coefficient := (projectSecond P boolBitEncoding).comp entry
  exact ((firstBit.fanout secondBit).fanout coefficient).transport
    (fun input => indexedBooleanPairRow input.1 input.2)
    (fun _ => rfl)

/-- The program evaluates one indexed pair row at the assignment. -/
@[simp] theorem indexedBooleanPairEntryProgram_run
    (assignment : List Bool)
    (entry : IndexedBooleanPairRow) :
    indexedBooleanPairEntryProgram.run (assignment, entry) =
      indexedBooleanPairRow assignment entry := rfl

/-- Construct all pair rows, paying for each physically supplied
indexed pair record and retaining the assignment word. -/
noncomputable def indexedBooleanPairRowsProgram :
    Program
      (List Bool × List IndexedBooleanPairRow)
      (List BooleanPairPhaseRow)
      (prodBitEncoding
        (listBitEncoding boolBitEncoding)
        (listBitEncoding indexedBooleanPairRowEncoding))
      (listBitEncoding pairPhaseRowEncoding) :=
  retainedWordRow indexedBooleanPairEntryProgram

/-- The program evaluates every indexed pair row at the assignment. -/
@[simp] theorem indexedBooleanPairRowsProgram_run
    (assignment : List Bool)
    (entries : List IndexedBooleanPairRow) :
    indexedBooleanPairRowsProgram.run (assignment, entries) =
      entries.map (indexedBooleanPairRow assignment) := rfl

/-- The evaluated pair rows have one entry per row. -/
@[simp] theorem indexedBooleanPairRowsProgram_length
    (assignment : List Bool)
    (entries : List IndexedBooleanPairRow) :
    (indexedBooleanPairRowsProgram.run
      (assignment, entries)).length = entries.length := by
  simp

/-- Construct unary and pair phase rows from the compact physical
input, with the total default behavior stated in the definitions. -/
def indexedBooleanPhaseRows
    (input : (List Bool × List (Fin 4)) ×
      List IndexedBooleanPairRow) :
    List BooleanUnaryPhaseRow ×
      List BooleanPairPhaseRow :=
  (input.1.1.mapIdx fun index bit =>
      (bit, input.1.2[index]?.getD 0),
    input.2.map (indexedBooleanPairRow input.1.1))

/-- Standard TM2 construction of all phase-table rows from the
indexed input. -/
noncomputable def indexedBooleanPhaseRowsProgram :
    Program
      ((List Bool × List (Fin 4)) ×
        List IndexedBooleanPairRow)
      (List BooleanUnaryPhaseRow ×
        List BooleanPairPhaseRow)
      indexedBooleanPhaseInputEncoding
      booleanPhaseTableInputEncoding := by
  let X := listBitEncoding boolBitEncoding
  let U := listBitEncoding phase4BitEncoding
  let M := listBitEncoding indexedBooleanPairRowEncoding
  let XU := prodBitEncoding X U
  let I := indexedBooleanPhaseInputEncoding
  let xu : Program ((List Bool × List (Fin 4)) ×
      List IndexedBooleanPairRow) (List Bool × List (Fin 4))
      I XU := projectFirst XU M
  let entries : Program ((List Bool × List (Fin 4)) ×
      List IndexedBooleanPairRow) (List IndexedBooleanPairRow)
      I M := projectSecond XU M
  let assignment := (projectFirst X U).comp xu
  let unary := (zipFramedListsWithDefault
    boolBitEncoding phase4BitEncoding 0).comp xu
  let pairs := indexedBooleanPairRowsProgram.comp
    (assignment.fanout entries)
  exact (unary.fanout pairs).transport
    indexedBooleanPhaseRows (fun _ => rfl)

/-- The program computes the phase rows of an indexed table. -/
@[simp] theorem indexedBooleanPhaseRowsProgram_run
    (input : (List Bool × List (Fin 4)) ×
      List IndexedBooleanPairRow) :
    indexedBooleanPhaseRowsProgram.run input =
      indexedBooleanPhaseRows input := rfl

/-- Exact phase of an indexed coefficient table. -/
def indexedBooleanPhase
    (input : (List Bool × List (Fin 4)) ×
      List IndexedBooleanPairRow) : Fin 4 :=
  booleanPhaseTable
    (indexedBooleanPhaseRows input).1
    (indexedBooleanPhaseRows input).2

/-- Standard polynomial-time TM2 evaluator from the compact indexed
table through the checked physical phase-table evaluator. -/
noncomputable def indexedBooleanPhaseProgram :
    Program
      ((List Bool × List (Fin 4)) ×
        List IndexedBooleanPairRow)
      (Fin 4)
      indexedBooleanPhaseInputEncoding
      phase4BitEncoding :=
  (booleanPhaseTableProgram.comp
    indexedBooleanPhaseRowsProgram).transport
      indexedBooleanPhase (fun _ => rfl)

/-- The program computes the phase of an indexed Boolean phase table at the given assignment. -/
@[simp] theorem indexedBooleanPhaseProgram_run
    (input : (List Bool × List (Fin 4)) ×
      List IndexedBooleanPairRow) :
    indexedBooleanPhaseProgram.run input =
      indexedBooleanPhase input := rfl

/-- The indexed program computes the exact mod-four polynomial of the
supplied unary and pair coefficients, including all phase signs. -/
theorem indexedBooleanPhaseProgram_cast
    (assignment : List Bool)
    (unary : List (Fin 4))
    (pairs : List IndexedBooleanPairRow) :
    ((indexedBooleanPhaseProgram.run
      ((assignment, unary), pairs)).val : ZMod 4) =
      ((assignment.mapIdx fun index bit =>
        if bit then
          ((unary[index]?.getD 0).val : ZMod 4)
        else 0).sum) +
      (pairs.map fun entry =>
        if assignment[entry.1.1]?.getD false &&
            assignment[entry.1.2]?.getD false && entry.2
        then (2 : ZMod 4) else 0).sum := by
  rw [indexedBooleanPhaseProgram_run]
  unfold indexedBooleanPhase
  rw [booleanPhaseTable_cast]
  simp [indexedBooleanPhaseRows, List.map_map,
    List.mapIdx_eq_ofFn, Function.comp_def,
    indexedBooleanPairRow]
  rfl

/-- A full upper-triangular matrix is represented by one physical indexed
record per pair `i < j`, carrying its supplied coefficient. The finite-set
list order is immaterial to the phase sum. -/
def upperTriangleIndexedRows {n : ℕ}
    (matrix : Fin n → Fin n → Bool) :
    List IndexedBooleanPairRow :=
  (List.finRange n).flatMap (fun i =>
    ((List.finRange n).filter (fun j => i < j)).map
      (fun j => ((i.val, j.val), matrix i j)))

private theorem ofFn_getD {α : Type} {n : ℕ}
    (values : Fin n → α) (index : Fin n) (default : α) :
    (List.ofFn values)[index.val]?.getD default =
      values index := by
  simp

private theorem sum_map_filter {α : Type}
    (entries : List α) (keep : α → Bool)
    (value : α → ZMod 4) :
    ((entries.filter keep).map value).sum =
      (entries.map fun entry =>
        if keep entry then value entry else 0).sum := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      cases h : keep entry <;> simp [h, ih]

private theorem sum_upperTriangle {n : ℕ}
    (value : Fin n → Fin n → ZMod 4) :
    ((List.finRange n).flatMap (fun i =>
      ((List.finRange n).filter
        (fun j => i < j)).map (fun j => value i j))).sum =
      ∑ pair ∈
        (Finset.univ.filter
          (fun pair : Fin n × Fin n => pair.1 < pair.2)),
        value pair.1 pair.2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [List.flatMap_def, List.sum_flatten,
    List.map_map]
  simp only [show List.finRange n =
    List.ofFn (fun i : Fin n => i) by rfl,
    List.map_ofFn, List.sum_ofFn,
    Function.comp_def]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [sum_map_filter]
  simp only [List.map_ofFn, List.sum_ofFn,
    Function.comp_def, decide_eq_true_eq]

/-- For a fully supplied upper-triangular matrix and unary coefficient
vector, the costed program computes the ordinary coordinate polynomial
exactly modulo four. `n` is a type index for this correctness theorem;
the machine input remains the three physically encoded lists. -/
theorem indexedBooleanPhase_upperTriangle
    {n : ℕ}
    (assignment : Fin n → Bool)
    (unary : Fin n → Fin 4)
    (matrix : Fin n → Fin n → Bool) :
    ((indexedBooleanPhaseProgram.run
      ((List.ofFn assignment, List.ofFn unary),
        upperTriangleIndexedRows matrix)).val : ZMod 4) =
      (∑ i : Fin n,
        if assignment i then ((unary i).val : ZMod 4) else 0) +
      (∑ pair ∈
        (Finset.univ.filter
          (fun pair : Fin n × Fin n => pair.1 < pair.2)),
        if assignment pair.1 && assignment pair.2 &&
            matrix pair.1 pair.2 then (2 : ZMod 4) else 0) := by
  rw [indexedBooleanPhaseProgram_cast]
  congr 1
  · simp [List.mapIdx_eq_ofFn, List.sum_ofFn]
  · simpa [upperTriangleIndexedRows,
      List.map_flatMap, List.map_map,
      Function.comp_def, ofFn_getD] using
      (sum_upperTriangle (fun i j =>
        if assignment i && assignment j && matrix i j
        then (2 : ZMod 4) else 0))

end SymPlGH.Complexity.Structured
