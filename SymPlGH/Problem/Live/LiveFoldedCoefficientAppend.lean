module

public import SymPlGH.Problem.Live.LiveFoldedOwnerAppend
public import SymPlGH.Problem.Folded.FoldedMeasuredOwnerNames
public import SymPlGH.Complexity.Structured.RetainedFramedFilter

/-!
# Advance live coefficient handles at a folded cut

Retirement clears a stable handle. The replacement uses the next
stable name, with its handle read in the prepared coefficient archive.
The order of surviving numbered sites stays the old order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_liveFoldedCoefficientAppend := natBitEncoding
abbrev LiveFoldedCoefficientAppend.O := optionBitEncoding N_liveFoldedCoefficientAppend
open LiveFoldedCoefficientAppend
abbrev LiveFoldedCoefficientAppend.Names := listBitEncoding N_liveFoldedCoefficientAppend
abbrev LiveFoldedCoefficientAppend.Index := listBitEncoding O
abbrev LiveFoldedCoefficientAppend.Retired := prodBitEncoding Names N_liveFoldedCoefficientAppend
abbrev LiveFoldedCoefficientAppend.Active := prodBitEncoding Names Retired
abbrev LiveFoldedCoefficientAppend.Slots := prodBitEncoding Index Retired

/-- Keep the stable positions of all earlier handles. The fresh
owner refers to the row appended by the same cut. -/
def appendLiveCoefficientHandleProgram :
    Program (List (Option ℕ) × (List ℕ × ℕ)) (List (Option ℕ)) Slots Index := by
  let rows := projectFirst Index Retired
  let suffix := projectSecond Index Retired
  let retired := (projectFirst Names N_liveFoldedCoefficientAppend).comp suffix
  let handle := (projectSecond Names N_liveFoldedCoefficientAppend).comp suffix
  let kept := (clearRetiredRowsProgram O none).comp (retired.fanout rows)
  exact (appendSingletonFramedList O).comp (kept.fanout ((optionSome N_liveFoldedCoefficientAppend).comp handle))

/-- Appending a live coefficient handle clears the retired positions of the index and appends `some
    handle`. -/
theorem appendLiveCoefficientHandleProgram_run (index : List (Option ℕ)) (retired : List ℕ) (handle : ℕ) :
    appendLiveCoefficientHandleProgram.run (index,retired,handle) =
      index.mapIdx (fun i row => if i ∈ retired then none else row) ++ [some handle] := by
  simp only [appendLiveCoefficientHandleProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,clearRetiredRowsProgram_run,optionSome_run,appendSingletonFramedList_run]

/-- Appending a coefficient handle places it at the new index. -/
theorem appendLiveCoefficientHandleProgram_atNew (index : List (Option ℕ)) (retired : List ℕ) (handle : ℕ) :
    let next := appendLiveCoefficientHandleProgram.run (index,retired,handle)
    next.length = index.length + 1 ∧ next[index.length]? = some (some handle) := by
  rw [appendLiveCoefficientHandleProgram_run]
  let survivor := index.mapIdx (fun i row => if i ∈ retired then none else row)
  have length : survivor.length = index.length := List.length_mapIdx
  change (survivor ++ [some handle]).length = index.length + 1 ∧
    (survivor ++ [some handle])[index.length]? = some (some handle)
  rw [← length]
  simp

/-- The numbered old-only successor has all exterior owners in
their entering order, followed by the new owner once. -/
def foldedNextOwnerNamesProgram :
    Program (List ℕ × (List ℕ × ℕ)) (List ℕ) Active Names := by
  let current := projectFirst Names Retired
  let tail := projectSecond Names Retired
  let fresh := (projectSecond Names N_liveFoldedCoefficientAppend).comp tail
  let retired := (projectFirst Names N_liveFoldedCoefficientAppend).comp tail
  let test : Program ((List ℕ × (List ℕ × ℕ)) × ℕ) Bool
      (prodBitEncoding Active N_liveFoldedCoefficientAppend) boolBitEncoding := by
    let input := projectFirst Active N_liveFoldedCoefficientAppend
    let entry := projectSecond Active N_liveFoldedCoefficientAppend
    let hit := retiredOwnerAddressProgram.comp ((retired.comp input).fanout entry)
    exact (ofFiniteDomain boolBitEncoding boolBitEncoding not).comp hit
  let exterior := retainedFramedFilter Active N_liveFoldedCoefficientAppend current test
  exact (appendSingletonFramedList N_liveFoldedCoefficientAppend).comp (exterior.fanout fresh)

/-- The next owner names are the current names that are not retired, followed by the fresh name. -/
theorem foldedNextOwnerNamesProgram_run (current retired : List ℕ) (fresh : ℕ) :
    foldedNextOwnerNamesProgram.run (current,retired,fresh) =
      current.filter (fun i => decide (i ∉ retired)) ++ [fresh] := by
  simp only [foldedNextOwnerNamesProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,retainedFramedFilter_run,retiredOwnerAddressProgram_run,ofFiniteDomain_run,
    appendSingletonFramedList_run,decide_not]

/-- A name lies in the next owner names exactly when it is current and not retired, or fresh. -/
theorem foldedNextOwnerNamesProgram_mem (current retired : List ℕ) (fresh i : ℕ) :
    i ∈ foldedNextOwnerNamesProgram.run (current,retired,fresh) ↔
      (i ∈ current ∧ i ∉ retired) ∨ i = fresh := by
  rw [foldedNextOwnerNamesProgram_run]
  simp only [List.mem_append,List.mem_filter,List.mem_singleton,decide_eq_true_eq]

end SymPlGH.Record
