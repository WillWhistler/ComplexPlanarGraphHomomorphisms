module

public import SymPlGH.Bridge.FixedMatrixActionEntryProgram
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Source-paid matrix action entry from canonical bounded exponents

The public input supplies a canonical binary source exponent row, a
unary degree bound, and a canonical binary target exponent row. A
fixed palette-coordinate selector and bounded binary-to-unary
conversion write the aligned factor-power list before invoking the
fixed-factor action entry machine. Thus no unary power list is an
external certificate in this endpoint.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Source-paid unary degree of one fixed matrix coordinate. The
coordinate and its positional index are compiled constants. -/
noncomputable def matrixActionDegreeAtProgram
    (ij : X × X) :
    Program (List ℕ × ℕ) ℕ
      (prodBitEncoding (listBitEncoding natBitEncoding)
        unaryNatBitEncoding) unaryNatBitEncoding := by
  let N := listBitEncoding natBitEncoding
  let U := unaryNatBitEncoding
  let I := prodBitEncoding N U
  let counts := projectFirst N U
  let bound := projectSecond N U
  let index := constant I natBitEncoding
    ((Fintype.equivFin (X × X)) ij).val
  let count := (selectFramedListGetD natBitEncoding 0).comp
    (index.fanout counts)
  exact boundedBinaryToUnary.comp (count.fanout bound)

/-- The degree program caps the count at a coordinate by the bound. -/
@[simp] theorem matrixActionDegreeAtProgram_run
    (ij : X × X) (counts : List ℕ) (bound : ℕ) :
    (matrixActionDegreeAtProgram ij).run (counts, bound) =
      min (counts[((Fintype.equivFin (X × X)) ij).val]?.getD 0)
        bound := by
  simp [matrixActionDegreeAtProgram]

/-- On a bounded canonical source row, the unary cap is inactive and
the selected coordinate is exact. -/
theorem matrixActionDegreeAtProgram_run_bounded
    (ij : X × X) (n : ℕ)
    (source : BoundedMonomialExponent (X × X) n) :
    (matrixActionDegreeAtProgram ij).run
      (boundedExponentBinaryCoordinates n source, n) =
        (source.1 ij).val := by
  rw [matrixActionDegreeAtProgram_run]
  have hselect :
      (boundedExponentBinaryCoordinates n source)[
        ((Fintype.equivFin (X × X)) ij).val]? =
          some (source.1 ij).val := by
    have hi : ((Fintype.equivFin (X × X)) ij).val <
        (boundedExponentBinaryCoordinates n source).length := by
      simpa only [boundedExponentBinaryCoordinates_length] using
        ((Fintype.equivFin (X × X)) ij).isLt
    rw [List.getElem?_eq_getElem hi]
    simp [boundedExponentBinaryCoordinates]
  rw [hselect]
  simp [Nat.min_eq_left
    (Nat.le_of_lt_succ (source.1 ij).isLt)]

/-- A fixed coordinate list compiles to one program that prints the
aligned unary factor-degree list. -/
noncomputable def matrixActionDegreeListProgram
    (coordinates : List (X × X)) :
    Program (List ℕ × ℕ) (List ℕ)
      (prodBitEncoding (listBitEncoding natBitEncoding)
        unaryNatBitEncoding)
      (listBitEncoding unaryNatBitEncoding) :=
  listFixedPrograms
    (prodBitEncoding (listBitEncoding natBitEncoding)
      unaryNatBitEncoding)
    unaryNatBitEncoding
    (coordinates.map matrixActionDegreeAtProgram)

/-- The costed writer prints exactly the direct action factors'
degree list on a bounded canonical source. -/
theorem matrixActionDegreeListProgram_run_bounded
    (coordinates : List (X × X)) (n : ℕ)
    (source : BoundedMonomialExponent (X × X) n) :
    (matrixActionDegreeListProgram coordinates).run
      (boundedExponentBinaryCoordinates n source, n) =
        matrixActionDegreeList coordinates n source := by
  simp only [matrixActionDegreeListProgram,
    listFixedPrograms_run, List.map_map,
    matrixActionDegreeList]
  apply List.map_congr_left
  intro ij hij
  exact matrixActionDegreeAtProgram_run_bounded ij n source

/-- Standard-TM2 producer of one fixed generator's bounded action
entry directly from canonical binary source and target rows, with
the changing degree supplied in unary. -/
noncomputable def fixedMatrixActionPublicEntryProgram
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K)
    (coordinates : List (X × X)) :
    Program ((List ℕ × ℕ) × List ℕ) P.K
      (prodBitEncoding
        (prodBitEncoding (listBitEncoding natBitEncoding)
          unaryNatBitEncoding)
        (listBitEncoding natBitEncoding)) P.bitEncoding := by
  let N := listBitEncoding natBitEncoding
  let U := unaryNatBitEncoding
  let S := prodBitEncoding N U
  let source := projectFirst S N
  let target := projectSecond S N
  let powers := (matrixActionDegreeListProgram coordinates).comp
    source
  let bound := (projectSecond N U).comp source
  exact (fixedMatrixActionEntryProgram P G coordinates).comp
    ((powers.fanout bound).fanout target)

/-- The public source-paid program computes the direct bounded action
entry with no separately supplied factor-degree list. -/
theorem fixedMatrixActionPublicEntryProgram_run
    {d : ℕ} (P : Presentation d)
    (G : Matrix X X P.K)
    (coordinates : List (X × X))
    (n : ℕ)
    (source target : BoundedMonomialExponent (X × X) n) :
    (fixedMatrixActionPublicEntryProgram P G coordinates).run
      ((boundedExponentBinaryCoordinates n source, n),
        boundedExponentBinaryCoordinates n target) =
      directBoundedMatrixActionEntry coordinates n G
        source target := by
  change (fixedMatrixActionEntryProgram P G coordinates).run
      (((matrixActionDegreeListProgram coordinates).run
          (boundedExponentBinaryCoordinates n source, n), n),
        boundedExponentBinaryCoordinates n target) = _
  rw [matrixActionDegreeListProgram_run_bounded,
    fixedMatrixActionEntryProgram_run]

end SymPlGH.Bridge
