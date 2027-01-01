module

public import SymPlGH.Bridge.Numeric.NumericInverseIndexTableComposition
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalLeftInverseTableProgram
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalLeftPerm
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalMixedCandidate

/-!
# Paid inverse table for the actual mixed physical left rows

The left physical code holds all copied gadget variables before all
copied free circles. The writer interleaves those rows per occurrence
and applies its fixed internal-variable numbering. This program
composes the paid inverse tables for those two exact permutations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

abbrev U_booleanCSPCaiFuMixedPhysicalLeftInverseTable := unaryNatBitEncoding
abbrev BooleanCSPCaiFuMixedPhysicalLeftInverseTable.Counts := prodBitEncoding U_booleanCSPCaiFuMixedPhysicalLeftInverseTable U_booleanCSPCaiFuMixedPhysicalLeftInverseTable
open BooleanCSPCaiFuMixedPhysicalLeftInverseTable
abbrev LN_booleanCSPCaiFuMixedPhysicalLeftInverseTable := listBitEncoding natBitEncoding

/-- The physical-to-writer permutation of the left rows is a fixed block permutation. -/
theorem PaletteFormalBoundary.physicalToWriterLeftRows_eq_fixedBlock
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (actual : PaletteFormalBoundary palette (fun _ : Fin n => false))
    (base blockCount : ℕ) :
    actual.physicalToWriterLeftRows base blockCount =
      fixedBlockRowPerm base blockCount
        (Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
          (actual.cert.labels vertex).1 = false} +
          actual.gadget.shape.circles)
        actual.physicalToWriterInternalSlot := rfl

/-- Paid inverse left-row index table, on unary counts. The gadget
itself is fixed at construction time, so its two local dimensions and
internal permutation are compiled as constants. -/
noncomputable def PaletteFormalBoundary.physicalLeftInverseTableProgram
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (actual : PaletteFormalBoundary palette (fun _ : Fin n => false)) :
    Program (ℕ × ℕ) (List ℕ) Counts LN_booleanCSPCaiFuMixedPhysicalLeftInverseTable := by
  let gadget := Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
    (actual.cert.labels vertex).1 = false}
  let circle := actual.gadget.shape.circles
  let dimensions : Program _ _ Counts LeftIndexUnaryParametersBits :=
    (Program.identity Counts).fanout
      (constant Counts Counts (gadget, circle))
  let separated := separatedLeftInverseTableProgram.comp dimensions
  let localTable := numericFixedBlockInverseRowTable (gadget + circle)
    actual.physicalToWriterInternalSlot
  exact numericInverseIndexTableComposeProgram.comp
    (separated.fanout localTable)

/-- The actual paid left table is the inverse of the full
separated-to-interleaved and fixed-local permutation. -/
theorem PaletteFormalBoundary.physicalLeftInverseTableProgram_run
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (actual : PaletteFormalBoundary palette (fun _ : Fin n => false))
    (base blockCount : ℕ) :
    let gadget := Fintype.card
      {vertex : Fin actual.gadget.shape.vertexCount //
        (actual.cert.labels vertex).1 = false}
    let circle := actual.gadget.shape.circles
    (actual.physicalLeftInverseTableProgram).run (base, blockCount) =
      List.ofFn (fun target : Fin
        (base + blockCount * (gadget + circle)) =>
        (((separatedToInterleavedLeftIndex base blockCount
            gadget circle).trans
          (actual.physicalToWriterLeftRows base blockCount)).symm
          target).val) := by
  dsimp only
  let gadget := Fintype.card
    {vertex : Fin actual.gadget.shape.vertexCount //
      (actual.cert.labels vertex).1 = false}
  let circle := actual.gadget.shape.circles
  change numericInverseIndexTableComposeProgram.run
    (separatedLeftInverseTableProgram.run
      ((base, blockCount), (gadget, circle)),
     (numericFixedBlockInverseRowTable (gadget + circle)
       actual.physicalToWriterInternalSlot).run (base, blockCount)) = _
  rw [separatedLeftInverseTableProgram_run,
    numericFixedBlockInverseRowTable_typed]
  rw [← actual.physicalToWriterLeftRows_eq_fixedBlock base blockCount]
  exact numericInverseIndexTableComposeProgram_typed
    (separatedToInterleavedLeftIndex base blockCount gadget circle)
    (actual.physicalToWriterLeftRows base blockCount)

/-- The paid table has precisely the dependent row-index type of the
actual padded physical code consumed by `numericRawRowReorderProgram`.
The source foreign-count equality is the only source-facing premise. -/
theorem actualCanonicalLeftInverseTable_exact
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table]))
    (selected : RawInstance.CheckedInstance (fixedTableFamily 3))
    (hcount : foreignVertexCount Q.palette
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source).code =
        selected.val.constraints.length) :
    (actual.physicalLeftInverseTableProgram).run
        (source.val.left.length, selected.val.constraints.length) =
      List.ofFn (fun target : Fin
        (actualCanonicalPaddedRaw Q table actual scalar hscalar
          htable source selected).left.length =>
        ((actualCanonicalPaddedLeftPerm Q table actual scalar hscalar
          htable source selected hcount).symm target).val) := by
  let base := source.val.left.length
  let blockCount := selected.val.constraints.length
  let gadget := Fintype.card
    {vertex : Fin actual.gadget.shape.vertexCount //
      (actual.cert.labels vertex).1 = false}
  let circle := actual.gadget.shape.circles
  have hsource := actualCanonicalPaddedLeftRows_length Q table actual
    scalar hscalar htable source selected hcount
  have htarget := actualCanonicalPaddedLeftRows_interleaved_length Q table
    actual scalar hscalar htable source selected hcount
  have hrun := actual.physicalLeftInverseTableProgram_run base blockCount
  have htyped := numericInverseIndexTableComposeProgram_typed
    (separatedToInterleavedLeftIndex base blockCount gadget circle)
    (actual.physicalToWriterLeftRows base blockCount)
  have hcast := numericInverseIndexTableComposeProgram_typed_cast
    (separatedToInterleavedLeftIndex base blockCount gadget circle)
    (actual.physicalToWriterLeftRows base blockCount)
    hsource htarget
  exact hrun.trans (htyped.symm.trans hcast)

end SymPlGH.Bridge
