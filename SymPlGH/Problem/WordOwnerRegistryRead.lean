module

public import SymPlGH.Problem.Initial.InitialWordOwnerRegistry
public import SymPlGH.Problem.CompiledWordOwnerPrefix

/-!
# Read each chronological word through its installed owner seat
-/

@[expose] public section

noncomputable section
set_option maxRecDepth 2400

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

variable {Kind : Type} {a w cols : ℕ}

local notation "Bundle" => Fin cols → OwnerCornerInstruction Kind a w cols

/-- Each installed word reads its compiled columns after translating
child addresses through the same registry. Coefficient instructions
may occupy other seats on the tape. -/
structure WordOwnerRegistry.Reads (tape : WordOwnerRegistry Kind a w cols) (rows : List Bundle) : Prop where
  count : tape.1.length = rows.length
  atWord : ∀ (i : ℕ) (row : Bundle), rows[i]? = some row → ∃ index, tape.1[i]? = some index ∧
    tape.2[index]? = some (fun col => bindWordOwnerAddresses tape.1 (row col))

private theorem same_prefix_read {α : Type} {xs ys : List α} (kept : xs <+: ys) {i : ℕ} {val : α}
    (read : xs[i]? = some val) : ys[i]? = some val := by
  obtain ⟨extra,rfl⟩ := kept
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).1]
  exact read

/-- Every address read from the owner registry fits the tape. -/
theorem WordOwnerRegistry.Reads.addresses_fit {tape : WordOwnerRegistry Kind a w cols} {rows : List Bundle}
    (reads : tape.Reads rows) : ∀ index ∈ tape.1, index < tape.2.length := by
  intro index onTape
  obtain ⟨i,within,found⟩ := List.mem_iff_getElem.mp onTape
  have inRows : i < rows.length := reads.count ▸ within
  have registered : tape.1[i]? = some index := by rw [List.getElem?_eq_getElem within,found]
  obtain ⟨actual,how,existsRow⟩ := reads.atWord i rows[i] (List.getElem?_eq_getElem inRows)
  have address : actual = index := Option.some.inj (how.symm.trans registered)
  rw [← address]
  exact (List.getElem?_eq_some_iff.mp existsRow).1

variable (kindBits : BitEncoding Kind)

/-- Appending a compiled word suffix installs precisely its new
columns. Earlier word reads may point through interleaved saved
coefficient rows. -/
theorem appendWordOwnerRowsProgram_reads (prior : WordOwnerRegistry Kind a w cols)
    (before added : List Bundle) (kept : prior.Reads before) (earlier : RawOwnerTapeEarlier (before ++ added)) :
    WordOwnerRegistry.Reads ((appendWordOwnerRowsProgram kindBits).run (prior,added)) (before ++ added) := by
  let next := (appendWordOwnerRowsProgram kindBits).run (prior,added)
  have wordsKept : prior.1 <+: next.1 := by
    simp only [next,appendWordOwnerRowsProgram_run]
    exact List.prefix_append _ _
  have tapeKept : prior.2 <+: next.2 := by
    simp only [next,appendWordOwnerRowsProgram_run]
    exact List.prefix_append _ _
  change next.Reads (before ++ added)
  refine ⟨?_,?_⟩
  · simp only [next,appendWordOwnerRowsProgram_run,List.length_append,List.length_mapIdx,kept.count]
  · intro i row found
    by_cases old : i < before.length
    · have old_read : before[i]? = some row := by
        rwa [List.getElem?_append_left old] at found
      obtain ⟨index,handle,stored⟩ := kept.atWord i row old_read
      refine ⟨index,same_prefix_read wordsKept handle,?_⟩
      have same : (fun col => bindWordOwnerAddresses next.1 (row col)) =
          (fun col => bindWordOwnerAddresses prior.1 (row col)) := by
        funext col
        apply bindWordOwnerAddresses_of_prefix wordsKept
        intro port child use
        exact (earlier i row found col port child use).trans (kept.count ▸ old)
      rw [same]
      exact same_prefix_read tapeKept stored
    · have newRow : added[i-before.length]? = some row := by
        rwa [List.getElem?_append_right (Nat.le_of_not_gt old)] at found
      have address : prior.1.length + (i-before.length) = i := by
        rw [kept.count]
        omega
      obtain ⟨_,_,wordRead,rowRead⟩ :=
        appendWordOwnerRowsProgram_addresses kindBits prior added (i-before.length) row newRow
      rw [address] at wordRead
      exact ⟨_,wordRead,rowRead⟩

end SymPlGH.Record
