module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedOccurrenceMachine
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedRecordProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import PlanarHom.SourceListRecode
public import PlanarHom.LocalProgramBridge

/-!
# Canonical field-mark rows in the source list encoding

The public parser supplies framed lists of framed binary natural words.
The checked source recoder prints both list levels in PlanarHom's
escaped binary-header format so the occurrence machine can read them.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity

noncomputable section

abbrev TwoSortedFieldedRowsRecode.localNat := SymPlGH.natBitEncoding
open TwoSortedFieldedRowsRecode
abbrev localRow := listBitEncoding localNat
abbrev TwoSortedFieldedRowsRecode.localRows := listBitEncoding localRow
abbrev sourceRow := BitEncoding.nat.list
abbrev TwoSortedFieldedRowsRecode.sourceRows := sourceRow.list

/-- The polynomial-time identity program between the two encodings. -/
def fieldedCanonicalRowToSourceProgram :
    Program (List ℕ) (List ℕ)
      localRow sourceRow.toFinEncoding := by
  have hraw : FP (BitEncoding.ofLocal localRow) sourceRow
      (id : List ℕ → List ℕ) := by
    have h := PlanarHom.SourceListRecode.fp_recode BitEncoding.nat
    exact FP.transportInput id (by intro row; rfl) h
  exact hraw.toLocalProgram sourceRow.toFinEncoding
    (by intro row; rfl)

/-- Running `fieldedCanonicalRowToSourceProgram` on `row` returns `row`. -/
@[simp] theorem fieldedCanonicalRowToSourceProgram_run
    (row : List ℕ) :
    fieldedCanonicalRowToSourceProgram.run row = row := rfl

/-- Both nested list levels are physically recoded. -/
def fieldedCanonicalRowsToSourceProgram :
    Program MarkRows MarkRows
      localRows sourceRows.toFinEncoding :=
  ((PlanarHom.SourceListRecode.program sourceRow).comp
    (mapFramedList fieldedCanonicalRowToSourceProgram)).transport
      id (by
        intro rows
        change rows.map id = rows
        simp)

/-- Running `fieldedCanonicalRowsToSourceProgram` on `rows` returns `rows`. -/
@[simp] theorem fieldedCanonicalRowsToSourceProgram_run
    (rows : MarkRows) :
    fieldedCanonicalRowsToSourceProgram.run rows = rows := rfl

/-- Recoding the canonical mark rows to the source encoding is polynomial-time computable. -/
theorem fieldedCanonicalRows_to_source :
    FP (BitEncoding.ofLocal localRows) sourceRows
      (id : MarkRows → MarkRows) := by
  have h := FP.ofLocalProgram fieldedCanonicalRowsToSourceProgram
  exact h.transportOutput (by intro rows; rfl)

end
end SymPlGH.TwoSorted
