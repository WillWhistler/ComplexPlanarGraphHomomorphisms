module

public import SymPlGH.Problem.BlackFace.BlackFaceIsolatedMarks
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedRecordProgram

/-!
# Evaluate the edgeless marked branch directly

The public word prints one mark row for each original vertex,
including empty rows. An edgeless input needs no selected face
and its value is the product of the isolated mark sums.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted PlanarCounting.Statement
open scoped BigOperators Classical

abbrev N_blackFaceEdgeless := natBitEncoding
abbrev Row_blackFaceEdgeless := listBitEncoding N_blackFaceEdgeless
abbrev Rows_blackFaceEdgeless := listBitEncoding Row_blackFaceEdgeless

variable {l r : ℕ} (P : Presentation l r)

/-- One exact nullary value per original site, multiplied in the
input field. For edgeless graphs this is the complete value. -/
def fieldedIsolatedRowsProgram : Program (FieldedInput P) P.field.K
    (fieldedInputBits P) (valueBitEncoding P.field.toValueCodecPresentation) :=
  let field := P.field.toValueCodecPresentation
  let left := (bitizedFieldListProductProgram field).comp (mapFramedList (checkerboardIsolatedMarkProgram field P.leftFields))
  let right := (bitizedFieldListProductProgram field).comp (mapFramedList (checkerboardIsolatedMarkProgram field P.rightFields))
  let marks := (projectSecond publicInputBits (prodBitEncoding Rows_blackFaceEdgeless Rows_blackFaceEdgeless)).comp (fieldedCanonicalRecordProgram P)
  (bitizedFieldMultiplicationProgram field).comp ((left.parallel right).comp marks)

private theorem mark_row_product {q n dim : ℕ} (F : SymPlGH.Statement.Presentation dim) (fields : List (Fin q → F.K))
    (marks : Fin n → List (Fin fields.length)) :
    ((List.ofFn (fun v => (marks v).map Fin.val)).map (checkerboardIsolatedMarkProgram F fields).run).prod =
      ∏ v, checkerboardIsolatedMarkValue F fields (marks v) := by
  rw [List.map_ofFn,List.prod_ofFn]
  exact Finset.prod_congr rfl (fun v _ => checkerboardIsolatedMarkProgram_exact F fields (marks v))

/-- On an edgeless source, the isolated rows program returns the product of the isolated mark
    values of all left and right vertices. -/
@[simp] theorem fieldedIsolatedRowsProgram_run (source : FieldedInput P) :
    (fieldedIsolatedRowsProgram P).run source =
      (∏ v, checkerboardIsolatedMarkValue P.field.toValueCodecPresentation P.leftFields (source.leftMarks v)) *
      ∏ v, checkerboardIsolatedMarkValue P.field.toValueCodecPresentation P.rightFields (source.rightMarks v) := by
  let field := P.field.toValueCodecPresentation
  let row {q : ℕ} (fields : List (Fin q → field.K)) :=
    (bitizedFieldListProductProgram field).comp (mapFramedList (checkerboardIsolatedMarkProgram field fields))
  change (bitizedFieldMultiplicationProgram field).run (((row P.leftFields).parallel (row P.rightFields)).run
    ((fieldedCanonicalRecordProgram P).run source).2) = _
  rw [fieldedCanonicalRecordProgram_run]
  change (bitizedFieldMultiplicationProgram field).run (((row P.leftFields).parallel (row P.rightFields)).run
    (source.publicRecord.2.1,source.publicRecord.2.2)) = _
  simp only [Program.parallel_run,bitizedFieldMultiplicationProgram_run,row,Program.comp_run,
    bitizedFieldListProductProgram_run,mapFramedList_run,FieldedInput.publicRecord]
  exact congrArg₂ (· * ·) (mark_row_product field P.leftFields source.leftMarks) (mark_row_product field P.rightFields source.rightMarks)

/-- On an edgeless input the costed isolated-site calculation
includes every declared vertex on both shores. -/
theorem fieldedIsolatedRowsProgram_exact (source : FieldedInput P) (edgeless : source.graph.val.edges = []) :
    (fieldedIsolatedRowsProgram P).run source = fieldedValue P source := by
  let left (v : Fin source.graph.val.leftVertices) (c : Fin l) : P.field.K :=
    ((source.leftMarks v).map (fun i => P.leftFields.get i c)).prod
  let right (v : Fin source.graph.val.rightVertices) (c : Fin r) : P.field.K :=
    ((source.rightMarks v).map (fun i => P.rightFields.get i c)).prod
  have emptyCount : source.graph.val.edges.length = 0 := congrArg List.length edgeless
  have : IsEmpty (Fin source.graph.val.edges.length) := ⟨fun e => by have := e.isLt; omega⟩
  have read : fieldedValue P source = ∑ a : Fin source.graph.val.leftVertices → Fin l,
      ∑ b : Fin source.graph.val.rightVertices → Fin r,
        (∏ v, left v (a v)) * ∏ v, right v (b v) := by
    unfold fieldedValue
    dsimp only
    simp only [Finset.prod_of_isEmpty,one_mul]
    rfl
  rw [fieldedIsolatedRowsProgram_run,read]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,← Fintype.prod_sum left,← Fintype.prod_sum right]
  rfl

end SymPlGH.Record
