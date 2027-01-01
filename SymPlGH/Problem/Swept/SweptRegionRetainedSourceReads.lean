module

public import SymPlGH.Problem.Swept.SweptRegionRetainedSources
public import SymPlGH.Problem.Folded.FoldedLiveWindowCounted

/-!
# Read both bank/source addresses of a swept owner
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2300

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- Each shore can add one source row. Every source of the entering
archive stays available under its original address. -/
theorem sweptRegionRetainedSources_counts (labels : Option ℕ × Option ℕ) (rows : List FoldedVacuumSource)
    (archive : FoldedOwnerSourceArchive) :
    let result := sweptRegionRetainedSources labels rows archive
    archive <+: result.2 ∧ result.2.length ≤ archive.length+2 := by
  let rightRows := rows.filter (fun row => row.2.2.1 != false)
  let leftRows := rows.filter (fun row => row.2.2.1 != true)
  let right := foldedRetainedSourceProgram.run ((labels.1,rightRows),archive)
  let left := foldedRetainedSourceProgram.run ((labels.2,leftRows),right.2)
  have first := foldedRetainedSourceProgram_sourceCount labels.1 rightRows archive
  have second := foldedRetainedSourceProgram_sourceCount labels.2 leftRows right.2
  change archive <+: right.2 ∧ right.2.length ≤ archive.length+1 at first
  change right.2 <+: left.2 ∧ left.2.length ≤ right.2.length+1 at second
  refine ⟨first.1.trans second.1,?_⟩
  change left.2.length ≤ _
  omega

/-- A printed right retained source carries the right label and an archive entry at its slot. -/
theorem sweptRegionRetainedSources_atRight (labels : Option ℕ × Option ℕ) (rows : List FoldedVacuumSource)
    (archive : FoldedOwnerSourceArchive) (slot : ℕ × ℕ) (earlier : ∀ source ∈ rows, source.2.1 < archive.length)
    (printed : (sweptRegionRetainedSources labels rows archive).1.1 = some slot) :
    labels.1 = some slot.2 ∧ ∃ reads, (sweptRegionRetainedSources labels rows archive).2[slot.1]? = some reads := by
  let rightRows := rows.filter (fun row => row.2.2.1 != false)
  let leftRows := rows.filter (fun row => row.2.2.1 != true)
  let right := foldedRetainedSourceProgram.run ((labels.1,rightRows),archive)
  let left := foldedRetainedSourceProgram.run ((labels.2,leftRows),right.2)
  obtain ⟨key,reads,found⟩ := foldedRetainedSourceProgram_readsAddress labels.1 rightRows archive slot
    (fun source seen => earlier source (List.mem_filter.mp seen).1) printed
  have retained := (foldedRetainedSourceProgram_sourceCount labels.2 leftRows right.2).1
  change right.2 <+: left.2 at retained
  have index : slot.1 < right.2.length := (List.getElem?_eq_some_iff.mp found).choose
  change right.2[slot.1]? = some reads at found
  rw [List.getElem?_eq_getElem index] at found
  exact ⟨key,reads,((List.prefix_iff_getElem?.mp retained) _ index).trans found⟩

/-- A printed left retained source carries the left label and an archive entry at its slot. -/
theorem sweptRegionRetainedSources_atLeft (labels : Option ℕ × Option ℕ) (rows : List FoldedVacuumSource)
    (archive : FoldedOwnerSourceArchive) (slot : ℕ × ℕ) (earlier : ∀ source ∈ rows, source.2.1 < archive.length)
    (printed : (sweptRegionRetainedSources labels rows archive).1.2 = some slot) :
    labels.2 = some slot.2 ∧ ∃ reads, (sweptRegionRetainedSources labels rows archive).2[slot.1]? = some reads := by
  let rightRows := rows.filter (fun row => row.2.2.1 != false)
  let leftRows := rows.filter (fun row => row.2.2.1 != true)
  let right := foldedRetainedSourceProgram.run ((labels.1,rightRows),archive)
  have previous := (foldedRetainedSourceProgram_sourceCount labels.1 rightRows archive).1
  exact foldedRetainedSourceProgram_readsAddress labels.2 leftRows right.2 slot
    (fun source seen => (earlier source (List.mem_filter.mp seen).1).trans_le previous.length_le) printed

end SymPlGH.Record
