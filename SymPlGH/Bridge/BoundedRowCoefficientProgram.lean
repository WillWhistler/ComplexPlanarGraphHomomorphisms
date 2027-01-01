module

public import SymPlGH.Bridge.BoundedExponentMarkerMultinomial
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Statement.FieldNaturalCastProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional

/-!
# A costed fixed-field row-power coefficient

The input carries a unary block of exponent markers for every matrix
coordinate, and a separate unary total-degree block. A fixed list of
row coefficients is compiled into the machine. The program multiplies
one field power per exponent block, multiplies by the exact multinomial
factor, and returns zero when the block lengths do not sum to the
declared total degree. A separate theorem connects correctly ordered
blocks to `directMatrixRowPowerTable`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)

/-- Product of fixed row coefficients raised to physical unary block
lengths. Missing row coefficients default to zero on arbitrary input. -/
def markerRowPowerProduct
    (rowValues : List P.K) (blocks : List (List Unit)) : P.K :=
  (blocks.mapIdx fun index block =>
    (rowValues[index]?.getD 0) ^ block.length).prod

/-- The costed field-power machine applied to a fixed row entry and
each physical exponent block. -/
noncomputable def markerRowPowerProductProgram
    (rowValues : List P.K) :
    Program (List (List Unit)) P.K
      (listBitEncoding (listBitEncoding unitBitEncoding))
      P.bitEncoding := by
  let U := listBitEncoding unitBitEncoding
  let B := listBitEncoding U
  let V := P.bitEncoding
  let values := constant B (listBitEncoding V) rowValues
  let paired :=
    (zipFramedListsWithDefault U V (0 : P.K)).comp
      ((Program.identity B).fanout values)
  let power := P.fieldPowerMarkersProgram.comp
    (swapProduct U V)
  let powers := (mapFramedList power).comp paired
  exact (P.fieldListProduct.comp powers).transport
    (markerRowPowerProduct P rowValues)
    (by
      intro blocks
      simp [markerRowPowerProduct, powers, power,
        paired, values, List.mapIdx_eq_ofFn]
      congr 1
      rw [List.ofFn_inj]
      funext index
      simp)

/-- The row power product program computes the row power product. -/
@[simp] theorem markerRowPowerProductProgram_run
    (rowValues : List P.K) (blocks : List (List Unit)) :
    (markerRowPowerProductProgram P rowValues).run blocks =
      markerRowPowerProduct P rowValues blocks := rfl

/-- Exact coefficient represented by physically supplied markers. -/
def markerRowPowerCoefficient
    (rowValues : List P.K)
    (powerMarkers : List Unit)
    (blocks : List (List Unit)) : P.K :=
  if blocks.flatten.length = powerMarkers.length then
    (markerMultinomial blocks : P.K) *
      markerRowPowerProduct P rowValues blocks
  else 0

/-- The complete standard TM2 coefficient program. The fixed row
values are part of the compiled machine, while both degree and
exponent allocations are paid for by physical unit markers. -/
noncomputable def markerRowPowerCoefficientProgram
    (rowValues : List P.K) :
    Program (List Unit × List (List Unit)) P.K
      (prodBitEncoding (listBitEncoding unitBitEncoding)
        (listBitEncoding (listBitEncoding unitBitEncoding)))
      P.bitEncoding := by
  let U := listBitEncoding unitBitEncoding
  let B := listBitEncoding U
  let I := prodBitEncoding U B
  let powerMarkers : Program (List Unit × List (List Unit))
      (List Unit) I U := projectFirst U B
  let blocks : Program (List Unit × List (List Unit))
      (List (List Unit)) I B := projectSecond U B
  let degree := (lengthFramedList unitBitEncoding).comp powerMarkers
  let total := (lengthFramedList unitBitEncoding).comp
    ((flattenFramedList unitBitEncoding).comp blocks)
  let valid := equal.comp (degree.fanout total)
  let multinomial :=
    (P.naturalCastProgram.comp multinomialFromMarkerBlocks).comp
      blocks
  let powers := (markerRowPowerProductProgram P rowValues).comp blocks
  let product := P.multiplicationProgram.comp
    (multinomial.fanout powers)
  let zero := constant I P.bitEncoding (0 : P.K)
  exact ((selectByBool P.bitEncoding).comp
    (valid.fanout (product.fanout zero))).transport
      (fun input => markerRowPowerCoefficient P rowValues
        input.1 input.2)
      (by
        rintro ⟨powerMarkersInput, blocksInput⟩
        simp [markerRowPowerCoefficient, valid, degree,
          total, multinomial, powers, product, zero,
          powerMarkers, blocks,
          markerMultinomial, List.length_flatten,
          eq_comm])

/-- The row power coefficient program computes the row power coefficient. -/
@[simp] theorem markerRowPowerCoefficientProgram_run
    (rowValues : List P.K)
    (powerMarkers : List Unit) (blocks : List (List Unit)) :
    (markerRowPowerCoefficientProgram P rowValues).run
        (powerMarkers, blocks) =
      markerRowPowerCoefficient P rowValues powerMarkers blocks := rfl

/-- A fixed row in the same finite-coordinate order as the canonical
marker blocks. This row is compiled as constant data into the machine. -/
noncomputable def boundedMatrixRowValues
    {X : Type} [Fintype X]
    (G : Matrix X X P.K) (row : X) : List P.K :=
  List.ofFn fun i : Fin (Fintype.card X) =>
    G row ((Fintype.equivFin X).symm i)

private theorem markerRowPowerProduct_ofFn
    {n : ℕ} (values : Fin n → P.K)
    (blocks : Fin n → List Unit) :
    markerRowPowerProduct P
        (List.ofFn values) (List.ofFn blocks) =
      ∏ i : Fin n, values i ^ (blocks i).length := by
  simp [markerRowPowerProduct, List.mapIdx_eq_ofFn,
    List.prod_ofFn]

/-- On canonical bounded-exponent markers, the field-power product is
the exact fixed matrix-row monomial factor. -/
theorem boundedMatrixRowMarkerProduct_eq
    {X : Type} [Fintype X] [DecidableEq X]
    (G : Matrix X X P.K) (row : X)
    (power : ℕ) (s : BoundedMonomialExponent X power) :
    markerRowPowerProduct P (boundedMatrixRowValues P G row)
        (boundedExponentMarkerBlocks power s) =
      ∏ column : X, G row column ^ (s.1 column).val := by
  rw [boundedMatrixRowValues, boundedExponentMarkerBlocks,
    markerRowPowerProduct_ofFn]
  simpa only [List.length_replicate] using
    (Equiv.prod_comp (Fintype.equivFin X).symm
      (fun column : X => G row column ^ (s.1 column).val))

/-- The canonical physical coefficient input agrees exactly with the
direct bounded row-power table from the algebraic action compiler. -/
theorem boundedMatrixRowPowerCoefficient_run
    {X : Type} [Fintype X] [DecidableEq X]
    (G : Matrix X X P.K) (row : X)
    (power : ℕ) (s : BoundedMonomialExponent X power) :
    (markerRowPowerCoefficientProgram P
        (boundedMatrixRowValues P G row)).run
      (List.replicate power (),
        boundedExponentMarkerBlocks power s) =
      directMatrixRowPowerTable G row power s := by
  rw [markerRowPowerCoefficientProgram_run]
  have hlength :
      (boundedExponentMarkerBlocks power s).flatten.length =
        ∑ column : X, (s.1 column).val := by
    rw [List.length_flatten, boundedExponentMarkerBlocks]
    simp only [List.map_ofFn, List.sum_ofFn]
    simpa only [List.length_replicate, Function.comp_def] using
      (Equiv.sum_comp (Fintype.equivFin X).symm
        (fun column : X => (s.1 column).val))
  have hmult :
      markerMultinomial (boundedExponentMarkerBlocks power s) =
        Nat.multinomial Finset.univ
          (fun column : X => (s.1 column).val) := by
    simpa only [multinomialFromMarkerBlocks_run] using
      (boundedExponentMarkerMultinomial_eq power s)
  simp only [markerRowPowerCoefficient,
    List.length_replicate, hlength,
    boundedMatrixRowMarkerProduct_eq,
    hmult]
  rfl

end SymPlGH.Bridge
