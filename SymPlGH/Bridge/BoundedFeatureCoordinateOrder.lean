module

public import SymPlGH.Bridge.FixedMatrixActionGridTableProgram
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Canonical source-paid bounded feature order

The changing feature type `BoundedMonomialExponent C n` depends on
input `n`, so one ordinary `Program ℕ _` cannot have it as a fixed
output type. The uniform TM2 writes a canonical row list instead:
the fixed-dimensional exponent grid, filtered by total degree at
most the unary input bound. A typed decode below carries only proofs;
its physical rows are exactly the writer's output.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Costed test that a binary positional exponent row has total
degree at most the retained unary bound. -/
noncomputable def boundedFeatureTotalDegreeProgram :
    Program (ℕ × List ℕ) Bool
      (prodBitEncoding unaryNatBitEncoding
        (listBitEncoding natBitEncoding)) boolBitEncoding := by
  let U := unaryNatBitEncoding
  let N := listBitEncoding natBitEncoding
  let bound := (unaryToBinary.comp (projectFirst U N))
  let next := successor.comp bound
  let total := naturalListSum.comp (projectSecond U N)
  exact lessThan.comp (total.fanout next)

/-- The total degree program tests whether the row sum is at most `n`. -/
@[simp] theorem boundedFeatureTotalDegreeProgram_run
    (n : ℕ) (row : List ℕ) :
    boundedFeatureTotalDegreeProgram.run (n, row) =
      decide (row.sum ≤ n) := by
  simp [boundedFeatureTotalDegreeProgram,
    Nat.lt_succ_iff]

/-- Uniform standard-TM2 printer for the canonical bounded-feature
coordinate order. The grid dimension is compiled from fixed `C`;
the changing degree is paid for by unary input `n`. -/
noncomputable def boundedFeatureCoordinateOrderProgram :
    Program ℕ (List (List ℕ))
      unaryNatBitEncoding
      (listBitEncoding (listBitEncoding natBitEncoding)) := by
  let U := unaryNatBitEncoding
  let N := listBitEncoding natBitEncoding
  let B := prodBitEncoding boolBitEncoding N
  let grid := fixedCountVectorGrid (Fintype.card C)
  let row := projectSecond U N
  let checked := boundedFeatureTotalDegreeProgram.fanout row
  let tagged := (retainedWordRow checked).comp
    ((Program.identity U).fanout grid)
  let accepted := (filterFramedList
    (projectFirst boolBitEncoding N)).comp tagged
  exact (mapFramedList
    (projectSecond boolBitEncoding N)).comp accepted

/-- Exact order printed by the uniform program: the fixed Cartesian
grid in its original order, restricted to total degree at most `n`. -/
theorem boundedFeatureCoordinateOrderProgram_run
    (n : ℕ) :
    (boundedFeatureCoordinateOrderProgram (C := C)).run n =
      ((fixedCountVectorGrid (Fintype.card C)).run n).filter
        (fun row => decide (row.sum ≤ n)) := by
  simp only [boundedFeatureCoordinateOrderProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run,
    retainedWordRow_run, filterFramedList_run,
    mapFramedList_run, projectFirst_run,
    projectSecond_run, boundedFeatureTotalDegreeProgram_run]
  let rows := (fixedCountVectorGrid (Fintype.card C)).run n
  change ((rows.map (fun row =>
      (decide (row.sum ≤ n), row))).filter
        (fun pair => pair.1)).map (fun pair => pair.2) =
      rows.filter (fun row => decide (row.sum ≤ n))
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      by_cases h : row.sum ≤ n
      · simp [h, ih]
      · simp [h, ih]

/-- Every printed feature row has the fixed coordinate length and
valid total degree. -/
theorem boundedFeatureCoordinateOrderProgram_mem
    (n : ℕ) (row : List ℕ)
    (hrow : row ∈
      (boundedFeatureCoordinateOrderProgram (C := C)).run n) :
    row.length = Fintype.card C ∧ row.sum ≤ n := by
  rw [boundedFeatureCoordinateOrderProgram_run] at hrow
  obtain ⟨hgrid, hvalid⟩ := List.mem_filter.mp hrow
  exact ⟨fixedCountVectorGrid_tuple_length _ _ _ hgrid,
    of_decide_eq_true hvalid⟩

/-- Every bounded feature's canonical row appears in the uniform
physical order. -/
theorem boundedExponentBinaryCoordinates_mem_featureOrder
    (n : ℕ) (feature : BoundedMonomialExponent C n) :
    boundedExponentBinaryCoordinates n feature ∈
      (boundedFeatureCoordinateOrderProgram (C := C)).run n := by
  rw [boundedFeatureCoordinateOrderProgram_run]
  apply List.mem_filter.mpr
  constructor
  · apply fixedCountVectorGrid_mem_of_bounded
    · exact boundedExponentBinaryCoordinates_length n feature
    · intro value hvalue
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hvalue
      exact Nat.le_of_lt_succ
        (feature.1 ((Fintype.equivFin C).symm i)).isLt
  · apply decide_eq_true
    have hsum := positionalExponentFinsupp_sum
      (boundedExponentBinaryCoordinates n feature)
      (boundedExponentBinaryCoordinates_length n feature)
    have hcanonical :
        positionalExponentFinsupp (C := C)
            (boundedExponentBinaryCoordinates n feature) =
          boundedExponentFinsupp C n feature := by
      rw [boundedExponentBinaryCoordinates_eq_finsuppRow,
        positionalExponentFinsupp_finsuppExponentRow]
    rw [← hsum, hcanonical,
      Finsupp.sum_fintype _ _ (by simp)]
    exact feature.2

/-- Decode a physically printed valid row to the unique bounded
feature with that canonical binary row. The row-membership proof is
erased; no extra bits accompany the decoded feature. -/
noncomputable def decodeBoundedFeatureRow
    (n : ℕ)
    (row : {row : List ℕ // row ∈
      (boundedFeatureCoordinateOrderProgram (C := C)).run n}) :
    BoundedMonomialExponent C n :=
  Classical.choose (positionalRow_boundedExponent n row.1
    (boundedFeatureCoordinateOrderProgram_mem n row.1 row.2).1
    (boundedFeatureCoordinateOrderProgram_mem n row.1 row.2).2)

/-- Decoding a bounded feature row and taking binary coordinates recovers the row. -/
@[simp] theorem decodeBoundedFeatureRow_binary
    (n : ℕ)
    (row : {row : List ℕ // row ∈
      (boundedFeatureCoordinateOrderProgram (C := C)).run n}) :
    boundedExponentBinaryCoordinates n
      (decodeBoundedFeatureRow n row) = row.1 :=
  (Classical.choose_spec (positionalRow_boundedExponent n row.1
    (boundedFeatureCoordinateOrderProgram_mem n row.1 row.2).1
    (boundedFeatureCoordinateOrderProgram_mem n row.1 row.2).2)).1

/-- Typed feature order used by the compact builder. Its bit-level
writer is the single uniform raw-row program above; the dependent
feature type changes with `n`. -/
noncomputable def boundedFeatureCoordinateOrder
    (n : ℕ) : List (BoundedMonomialExponent C n) :=
  (((boundedFeatureCoordinateOrderProgram (C := C)).run n).attach).map
    (decodeBoundedFeatureRow n)

/-- Encoding the typed order as canonical binary rows recovers the
exact output of the costed uniform writer. -/
theorem boundedFeatureCoordinateOrder_binaryRows
    (n : ℕ) :
    (boundedFeatureCoordinateOrder (C := C) n).map
      (boundedExponentBinaryCoordinates n) =
      (boundedFeatureCoordinateOrderProgram (C := C)).run n := by
  simp [boundedFeatureCoordinateOrder,
    List.map_map, decodeBoundedFeatureRow_binary]

/-- Canonical binary bounded-exponent rows identify features. -/
theorem boundedExponentBinaryCoordinates_injective
    (n : ℕ) :
    Function.Injective
      (boundedExponentBinaryCoordinates (X := C) n) := by
  intro first second hrow
  have hfs := congrArg
    (positionalExponentFinsupp (C := C)) hrow
  simp only [boundedExponentBinaryCoordinates_eq_finsuppRow,
    positionalExponentFinsupp_finsuppExponentRow] at hfs
  exact boundedExponentFinsupp_injective C n hfs

/-- The typed order covers every bounded feature needed by the
compact positive-word basis builder. -/
theorem boundedFeatureCoordinateOrder_cover
    (n : ℕ) (feature : BoundedMonomialExponent C n) :
    feature ∈ boundedFeatureCoordinateOrder (C := C) n := by
  have hraw := boundedExponentBinaryCoordinates_mem_featureOrder
    n feature
  rw [← boundedFeatureCoordinateOrder_binaryRows] at hraw
  obtain ⟨candidate, hcandidate, hsame⟩ := List.mem_map.mp hraw
  have heq : candidate = feature :=
    boundedExponentBinaryCoordinates_injective n hsame
  exact heq ▸ hcandidate

/-- The typed order has at most the polynomial number of rows in
the source-paid Cartesian grid. -/
theorem boundedFeatureCoordinateOrder_length_le
    (n : ℕ) :
    (boundedFeatureCoordinateOrder (C := C) n).length ≤
      (n + 1) ^ Fintype.card C := by
  rw [boundedFeatureCoordinateOrder,
    List.length_map, List.length_attach,
    boundedFeatureCoordinateOrderProgram_run]
  exact (List.length_filter_le _ _).trans_eq
    (fixedCountVectorGrid_length (Fintype.card C) n)

end SymPlGH.Bridge
