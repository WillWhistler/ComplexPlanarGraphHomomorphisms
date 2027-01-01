module

public import SymPlGH.Problem.CaiChen.CaiChenEntryRayClassSource
public import SymPlGH.Problem.CaiChen.CaiChenRowClassPermutation

/-!
# Ray-class witness frames at an entry-defined split

The computed table provides numeric names for the exact nonzero
rays. Preservation of the equal-ray relation suffices for every
reordered type search and for the requested fibre itself.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured

variable {Context : Type} {d : ℕ}
variable (P : Presentation d) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (writer : Program (Context × List (Fin d)) (List P.K)
  (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))) (listBitEncoding P.bitEncoding))
variable (arity : Context → ℕ)
variable (f : (context : Context) → (Fin (arity context + 1) → Fin d) → P.K)

local notation "Active" => fun context tuple => nonplanarRowVector (f context) tuple ≠ 0
local notation "Rows" => fun context tuple => nonplanarRowVector (f context) tuple

/-- Entry ray tables certified against the functions of the contexts. -/
abbrev EntryRayCertifiedTable (P : Presentation d) (arity : Context → ℕ)
    (f : (context : Context) → (Fin (arity context + 1) → Fin d) → P.K) :=
  {table : RayClassTableContext P Context //
    IsCompleteRayClassTable P arity (fun context tuple => nonplanarRowVector (f context) tuple ≠ 0)
      (fun context tuple => nonplanarRowVector (f context) tuple) table}

local notation "Table" => EntryRayCertifiedTable P arity f
local notation "TableBits" => BitEncoding.restrict (rayClassTableContextEncoding P contextBits)
  (IsCompleteRayClassTable P arity (Active) (Rows))
local notation "name" => suppliedRayClassLabel P contextBits writer fallback

variable (exactRow : ∀ context tuple, nonplanarRowVector (f context) tuple ≠ 0 →
  writer.run (context, List.ofFn tuple) = List.ofFn (nonplanarRowVector (f context) tuple))
variable (reset : PhysicalTypeSearchFullState (EntryRayCertifiedTable P arity f) d)
variable (movedReset : PhysicalTypeSearchFullState (NumericSwapSequenceContext (EntryRayCertifiedTable P arity f)) d)

/-- Produce an exact nonzero-ray witness frame from a certified table
and the ambient support witness. -/
def entryRayClassFrameProgram :
    Program ((EntryRayCertifiedTable P arity f × (List Unit × List (List (Fin d)))) × Fin d)
      (List (List (Fin d)))
      (prodBitEncoding (prodBitEncoding TableBits (physicalTypeSearchSourceEncoding d)) (finBitEncoding d))
      (listBitEncoding (listBitEncoding (finBitEncoding d))) :=
  physicalClassFrameFromSupportProgram TableBits fallback operation
    (fun table : Table => arity table.val.1)
    (fun table tuple => (Active) table.val.1 tuple)
    name
    (suppliedRayClassLabelOracle P contextBits arity (Active) (Rows) writer exactRow fallback) reset movedReset

/-- The ambient and reordered Type Partition promises follow from
the same equal-ray preservation. The printed rows frame the actual
fibre and have the expected arity. A nullary prefix is evaluated
directly without requesting a class frame. -/
theorem entryRayClassFrameProgram_correct
    (malTsev : IsMalTsev operation) (table : EntryRayCertifiedTable P arity f)
    (positive : 0 < arity table.val.1)
    (preserves : PreservesRelation operation (fun tuple => (Active) table.val.1 tuple))
    (preservesPairs : PreservesRelation operation (NonplanarNonzeroRowRayRelation P (f table.val.1)))
    (markers : List Unit) (markerCount : markers.length = arity table.val.1)
    (ambient : List (List (Fin d))) (rowLengths : ∀ row ∈ ambient, row.length = arity table.val.1)
    (frame : MalTsevFrame (fun tuple => (Active) table.val.1 tuple) (fun tuple => List.ofFn tuple ∈ ambient))
    (classId : Fin d) :
    let rows := (entryRayClassFrameProgram P contextBits fallback operation writer arity f exactRow reset movedReset).run
      ((table, (markers, ambient)), classId)
    (∀ row ∈ rows, row.length = arity table.val.1) ∧
      MalTsevFrame (LabelledClassFiber (fun tuple => (Active) table.val.1 tuple) (name table) classId)
        (fun tuple => List.ofFn tuple ∈ rows) := by
  let support := (Active) table.val.1
  let ray := fun tuple => projectiveRay P.K ((Rows) table.val.1 tuple)
  have faithful : ∀ first second, support first → support second →
      ((name) table first = (name) table second ↔ ray first = ray second) :=
    suppliedRayClassLabel_eq_iff_ray_eq_at P contextBits arity (Active) (Rows) writer fallback table
      (exactRow table.val.1)
  have partition := suppliedRayClassLabel_typePartition_of_row_relation P contextBits fallback operation writer
    arity f table malTsev preservesPairs (exactRow table.val.1)
  have pairs : PreservesRelation operation (RowClassPairRelation support ray) := by
    let pairClass := nonzeroRowRayRelation_iff_rowClassPair
      (front := arity table.val.1) (suffix := 0) P (f table.val.1)
    intro first second third a b c
    exact (pairClass _).mp (preservesPairs first second third
      ((pairClass first).mpr a) ((pairClass second).mpr b) ((pairClass third).mpr c))
  have fibre : PreservesRelation operation (LabelledClassFiber support (name table) classId) := by
    by_cases attained : ∃ representative, LabelledClassFiber support (name table) classId representative
    · obtain ⟨representative, active, label⟩ := attained
      have description : LabelledClassFiber support (name table) classId =
          (fun tuple => support tuple ∧ ray tuple = ray representative) := by
        funext tuple
        apply propext
        constructor
        · rintro ⟨live, equal⟩
          exact ⟨live, (faithful tuple representative live active).mp (equal.trans label.symm)⟩
        · rintro ⟨live, equal⟩
          exact ⟨live, ((faithful tuple representative live active).mpr equal).trans label⟩
      rw [description]
      exact preserves_nonzeroRowRayFiber P (f table.val.1) operation malTsev preservesPairs representative
    · intro first second third impossible _ _
      exact False.elim (attained ⟨first, impossible⟩)
  exact physicalClassFrameFromSupportProgram_correct TableBits fallback operation
    (fun table : Table => arity table.val.1) (fun table tuple => (Active) table.val.1 tuple)
    name (suppliedRayClassLabelOracle P contextBits arity (Active) (Rows) writer exactRow fallback)
    reset movedReset malTsev table positive preserves partition
    (fun chosen => isPrefixTypePartition_of_rowClasses_swapSequence support ray (name table)
      faithful operation malTsev pairs (selectedSwapWordPositionsPositive positive chosen))
    markers markerCount ambient rowLengths frame classId fibre

end SymPlGH.Problem.CaiChen
