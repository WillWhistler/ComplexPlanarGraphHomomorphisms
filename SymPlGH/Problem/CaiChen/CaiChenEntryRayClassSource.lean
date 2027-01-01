module

public import SymPlGH.Problem.CaiChen.CaiChenEntryRayTable
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSuppliedRayLabel

/-!
# Certified ray tables for variable-size entry contexts

The row-table output carries a mathematical certificate with no
extra bits. The generic table oracle therefore reads a class name
from the paid row writer, and the exact labels satisfy Type
Partition under preservation of the nonzero equal-ray relation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured

variable {Context : Type} {d : ℕ} (P : Presentation d) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (writer : Program (Context × List (Fin d)) (List P.K)
  (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))) (listBitEncoding P.bitEncoding))
variable (arity : Context → ℕ)
variable (f : (context : Context) → (Fin (arity context + 1) → Fin d) → P.K)

local notation "Source" => entryRaySourceBits contextBits d
local notation "Table" => rayClassTableContextEncoding P contextBits
local notation "supported" => fun context tuple => nonplanarRowVector (f context) tuple ≠ 0
local notation "rows" => fun context tuple => nonplanarRowVector (f context) tuple

/-- Conditions checked at the current split, with its arity and exact
function determined by its retained context. -/
def IsEntryRayTableInput (source : EntryRaySource Context d) : Prop :=
  IsEntryRaySourceAt P contextBits operation writer (f source.1) source ∧
    (nonplanarNonzeroRowRaySet P (f source.1)).card ≤ d ∧
    PreservesRelation operation (NonplanarNonzeroRowRayRelation P (f source.1))

/-- Run the row search while retaining the original entry context
and attach its proof-erased exactness certificate. -/
def certifiedEntryRayTableProgram (malTsev : IsMalTsev operation) :
    Program {input : EntryRaySource Context d //
        IsEntryRayTableInput P contextBits operation writer arity f input}
      {table : RayClassTableContext P Context //
        IsCompleteRayClassTable P arity (supported) (rows) table}
      (BitEncoding.restrict Source (IsEntryRayTableInput P contextBits operation writer arity f))
      (BitEncoding.restrict Table (IsCompleteRayClassTable P arity (supported) (rows))) := by
  let unverified :=
    (projectFirst contextBits (physicalTypeSearchSourceEncoding d)).fanout
      (entryRayTableProgram P contextBits fallback operation writer)
  refine unverified.restrictInput.certifyOutput ?_
  intro source
  exact entryRayTableProgram_complete P contextBits fallback operation writer (f source.val.1) source.val
    malTsev source.property.1 source.property.2.1 source.property.2.2

/-- The certified entry ray table program computes the ray table. -/
@[simp] theorem certifiedEntryRayTableProgram_run_val (malTsev : IsMalTsev operation)
    (source : {input : EntryRaySource Context d //
      IsEntryRayTableInput P contextBits operation writer arity f input}) :
    ((certifiedEntryRayTableProgram P contextBits fallback operation writer arity f malTsev).run source).val =
      (source.val.1, (entryRayTableProgram P contextBits fallback operation writer).run source.val) := rfl

/-- A certified table gives the exact generic Type Partition used by
the physical class-frame splitter. -/
theorem suppliedRayClassLabel_typePartition_of_row_relation
    (table : {table : RayClassTableContext P Context //
      IsCompleteRayClassTable P arity (supported) (rows) table})
    (malTsev : IsMalTsev operation)
    (preserves : PreservesRelation operation (NonplanarNonzeroRowRayRelation P (f table.val.1)))
    (exactRow : ∀ tuple, nonplanarRowVector (f table.val.1) tuple ≠ 0 →
      writer.run (table.val.1, List.ofFn tuple) = List.ofFn (nonplanarRowVector (f table.val.1) tuple)) :
    IsPrefixTypePartition (fun tuple => nonplanarRowVector (f table.val.1) tuple ≠ 0)
      (suppliedRayClassLabel P contextBits writer fallback table) := by
  apply isPrefixTypePartition_of_structuralClasses _
    (fun tuple => projectiveRay P.K (nonplanarRowVector (f table.val.1) tuple))
  · exact suppliedRayClassLabel_eq_iff_ray_eq_at P contextBits arity (supported) (rows)
      writer fallback table exactRow
  · exact nonzeroRowRay_prefixClasses_partition P (f table.val.1) operation malTsev preserves

end SymPlGH.Problem.CaiChen
