module

public import SymPlGH.Problem.CSPConstraintDedupScope
public import SymPlGH.Complexity.Structured.FramedListDedup
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid first-occurrence scope packet

Mathlib's `List.dedup` keeps the last occurrence of each ID. The
framed-list deduplication machine keeps first occurrences.
This module uses that latter order explicitly and proves its own
surjective occurrence map. Both scope orders contain exactly the same
variable IDs; the generated schedule's table law is independent of
which distinct-variable order was chosen.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev CSPFirstScopeProgram.N := natBitEncoding
open CSPFirstScopeProgram
abbrev CSPFirstScopeProgram.L := listBitEncoding N
abbrev CSPFirstScopeProgram.Input := RawConstraint.bitEncoding

/-- Extract the actual public ordered scope from the raw constraint
word by discarding its label frame. -/
noncomputable def RawConstraint.scopeProgram :
    Program RawConstraint (List ℕ) Input L where
  run item := item.scope
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawConstraint.serialise)
      (function := fun item : RawConstraint => item.scope)
      (raw := (projectSecond N L).outputSize)
    · intro item; rfl
    · intro item; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawConstraint.serialise)
      (function := fun item : RawConstraint => item.scope)
      (raw := (projectSecond N L).polytime)
    · intro item; rfl
    · intro item; rfl

/-- The scope program reads the scope of a raw constraint. -/
@[simp] theorem RawConstraint.scopeProgram_run
    (item : RawConstraint) :
    RawConstraint.scopeProgram.run item = item.scope := rfl

/-- Distinct variable IDs in first-occurrence order, as printed by
the standard framed-list deduplication machine. -/
noncomputable def RawConstraint.firstScope
    (item : RawConstraint) : List ℕ :=
  (dedupFramedList N).run item.scope

/-- The polynomial-time program sending `item` to `item.firstScope`. -/
noncomputable def RawConstraint.firstScopeProgram :
    Program RawConstraint (List ℕ) Input L :=
  (dedupFramedList N).comp RawConstraint.scopeProgram

/-- The first scope program computes the first-occurrence scope. -/
@[simp] theorem RawConstraint.firstScopeProgram_run
    (item : RawConstraint) :
    RawConstraint.firstScopeProgram.run item =
      item.firstScope := rfl

/-- The first-occurrence scope has no repetitions. -/
theorem RawConstraint.firstScope_nodup
    (item : RawConstraint) : item.firstScope.Nodup :=
  dedupFramedList_run_nodup N item.scope

/-- A variable occurs in the first-occurrence scope exactly when it occurs in the scope. -/
theorem RawConstraint.mem_firstScope_iff
    (item : RawConstraint) (value : ℕ) :
    value ∈ item.firstScope ↔ value ∈ item.scope :=
  mem_dedupFramedList_run N item.scope value

/-- Every public occurrence has a checked numeric position in the
machine's distinct-variable row. -/
noncomputable def RawConstraint.occurrenceToFirst
    (item : RawConstraint) (port : Fin item.scope.length) :
    Fin item.firstScope.length :=
  ⟨item.firstScope.idxOf (item.scope.get port),
    List.idxOf_lt_length_of_mem
      ((item.mem_firstScope_iff _).mpr
        (List.get_mem item.scope port))⟩

/-- Each occurrence reads the same variable in the first-occurrence scope. -/
theorem RawConstraint.firstScope_get_occurrenceToFirst
    (item : RawConstraint) (port : Fin item.scope.length) :
    item.firstScope.get (item.occurrenceToFirst port) =
      item.scope.get port :=
  List.idxOf_get (List.idxOf_lt_length_of_mem
    ((item.mem_firstScope_iff _).mpr
      (List.get_mem item.scope port)))

/-- The map from occurrences to first occurrences is surjective. -/
theorem RawConstraint.occurrenceToFirst_surjective
    (item : RawConstraint) :
    Function.Surjective item.occurrenceToFirst := by
  intro position
  have hmem : item.firstScope.get position ∈ item.scope :=
    (item.mem_firstScope_iff _).mp
      (List.get_mem item.firstScope position)
  obtain ⟨port, hport⟩ := List.mem_iff_get.mp hmem
  refine ⟨port, ?_⟩
  apply Fin.ext
  change item.firstScope.idxOf (item.scope.get port) = position.val
  rw [hport]
  exact List.get_idxOf item.firstScope_nodup position

/-- The fully numeric packet consumed by the source-paid fold: first
scope width and one distinct-position ID per original port. -/
noncomputable def RawConstraint.firstScopePacket
    (item : RawConstraint) : ℕ × List ℕ :=
  (item.firstScope.length,
   List.ofFn (fun port : Fin item.scope.length =>
     (item.occurrenceToFirst port).val))

/-- The first-index lookup scans the physical distinct-scope row for
each original public variable ID. -/
noncomputable def RawConstraint.firstScopePacketProgram :
    Program RawConstraint (ℕ × List ℕ)
      Input (prodBitEncoding N L) := by
  let scope := RawConstraint.scopeProgram
  let distinct := RawConstraint.firstScopeProgram
  let width := (lengthFramedList N).comp distinct
  let firstPosition := (firstIndexFramedList N).comp
    (swapProduct L N)
  let occurrence := (retainedWordRow firstPosition).comp
    (distinct.fanout scope)
  exact width.fanout occurrence

/-- The first scope packet program computes the first scope with the occurrence map. -/
@[simp] theorem RawConstraint.firstScopePacketProgram_run
    (item : RawConstraint) :
    RawConstraint.firstScopePacketProgram.run item =
      item.firstScopePacket := by
  simp [RawConstraint.firstScopePacketProgram,
    RawConstraint.firstScopePacket,
    RawConstraint.occurrenceToFirst]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp

end SymPlGH.Problem.CSP
