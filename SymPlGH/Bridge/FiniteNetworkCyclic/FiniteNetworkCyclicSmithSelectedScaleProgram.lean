module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithScaleProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedSystem
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed scaling of one selected cyclic row

The row index, modulus and scalar are fixed program parameters. The
dimension is printed unary and the equation list is physically framed;
the program scans those frames and changes exactly the selected row.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSmithSelectedScaleProgram.N := natBitEncoding
open FiniteNetworkCyclicSmithSelectedScaleProgram
abbrev FiniteNetworkCyclicSmithSelectedScaleProgram.Term := prodBitEncoding N N
abbrev FiniteNetworkCyclicSmithSelectedScaleProgram.Terms := listBitEncoding Term
abbrev FiniteNetworkCyclicSmithSelectedScaleProgram.Row := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicSmithSelectedScaleProgram.Rows := listBitEncoding Row
abbrev FiniteNetworkCyclicSmithSelectedScaleProgram.Indexed := prodBitEncoding N Row
abbrev FiniteNetworkCyclicSmithSelectedScaleProgram.Cell := prodBitEncoding N Indexed

/-- On a generated frame index, scale only the selected row. -/
noncomputable def cyclicSelectedScaleCellProgram
    (modulus scalar : ℕ) :
    Program (ℕ × (ℕ × NumericRow)) NumericRow Cell Row := by
  let selected : Program _ ℕ Cell N := projectFirst N Indexed
  let indexed : Program _ (ℕ × NumericRow) Cell Indexed :=
    projectSecond N Indexed
  let index : Program _ ℕ Cell N :=
    (projectFirst N Row).comp indexed
  let row : Program _ NumericRow Cell Row :=
    (projectSecond N Row).comp indexed
  let sameIndex : Program _ Bool Cell boolBitEncoding :=
    equal.comp (index.fanout selected)
  let scaled : Program _ NumericRow Cell Row :=
    (cyclicScaleRowProgram modulus scalar).comp row
  exact (selectByBool Row).comp
    (sameIndex.fanout (scaled.fanout row))

/-- The selected scaling cell program scales only the selected row. -/
@[simp] theorem cyclicSelectedScaleCellProgram_run
    (modulus scalar selected index : ℕ)
    (row : NumericRow) :
    (cyclicSelectedScaleCellProgram modulus scalar).run
        (selected, (index, row)) =
      if index = selected then scaleRow modulus scalar row
      else row := by
  simp [cyclicSelectedScaleCellProgram]

/-- The source-paid row scan keeps every unselected equation literal. -/
noncomputable def cyclicSelectedScaleRowsProgram
    (modulus scalar selected : ℕ) :
    Program (List NumericRow) (List NumericRow) Rows Rows := by
  let selectedWord : Program _ ℕ Rows N :=
    constant Rows N selected
  exact (indexedRetainedWordRow
    (cyclicSelectedScaleCellProgram modulus scalar)).comp
      (selectedWord.fanout (Program.identity Rows))

/-- The selected scaling program scales the selected row. -/
@[simp] theorem cyclicSelectedScaleRowsProgram_run
    (modulus scalar selected : ℕ)
    (rows : List NumericRow) :
    (cyclicSelectedScaleRowsProgram modulus scalar selected).run rows =
      rows.mapIdx fun index row =>
        if index = selected then scaleRow modulus scalar row else row := by
  simp [cyclicSelectedScaleRowsProgram]

/-- Selected row scaling on the dimension-paid system encoding. -/
noncomputable def cyclicSelectedScaleSystemProgram
    (modulus scalar selected : ℕ) :
    Program SystemWord SystemWord
      sizedSystemEncoding sizedSystemEncoding := by
  let count : Program _ ℕ sizedSystemEncoding
      unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Rows
  let rows : Program _ (List NumericRow) sizedSystemEncoding Rows :=
    projectSecond unaryNatBitEncoding Rows
  exact count.fanout
    ((cyclicSelectedScaleRowsProgram modulus scalar selected).comp rows)

/-- The selected scaling program acts on a system. -/
@[simp] theorem cyclicSelectedScaleSystemProgram_run
    (modulus scalar selected : ℕ) (system : SystemWord) :
    (cyclicSelectedScaleSystemProgram modulus scalar selected).run
        system =
      (system.1, system.2.mapIdx fun index row =>
        if index = selected then scaleRow modulus scalar row else row) := by
  simp [cyclicSelectedScaleSystemProgram]

/-- A pointwise predicate comparison lifts through a physical indexed
row map without changing the number or order of rows. -/
theorem forall_mapIdx_iff
    {α β : Type} (entries : List α)
    (f : ℕ → α → β) (P : β → Prop) (Q : α → Prop)
    (hpoint : ∀ index (hindex : index < entries.length),
      P (f index entries[index]) ↔ Q entries[index]) :
    (∀ value ∈ entries.mapIdx f, P value) ↔
      ∀ value ∈ entries, Q value := by
  simp only [List.forall_mem_iff_getElem]
  constructor
  · intro h index hindex
    have hmapped : index < (entries.mapIdx f).length := by
      simpa only [List.length_mapIdx] using hindex
    have hvalue := h index hmapped
    rw [List.getElem_mapIdx] at hvalue
    exact (hpoint index hindex).1 hvalue
  · intro h index hindex
    have horiginal : index < entries.length := by
      simpa only [List.length_mapIdx] using hindex
    rw [List.getElem_mapIdx]
    exact (hpoint index horiginal).2 (h index horiginal)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
