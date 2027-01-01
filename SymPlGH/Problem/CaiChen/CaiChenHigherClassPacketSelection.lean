module

public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketSelectorProgram

/-!
# Selection facts for completed higher class entries

The first-match scan retains a literal entry from the physical
input, and an absent result means no entry's class frame accepted
the queried prefix.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

private noncomputable def entryFlags
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : List (Fin d))
    (entries : List (SplitLocalClassEntry P)) : List Bool :=
  entries.map fun entry =>
    (higherClassMembershipProgram d default operation).run
      (entry.2.2, target)

/-- A returned entry was physically present and its frame scan
accepted the target. -/
theorem higherClassFirstMatchingEntryProgram_some_sound
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : List (Fin d))
    (entries : List (SplitLocalClassEntry P))
    (entry : SplitLocalClassEntry P)
    (hselected :
      (higherClassFirstMatchingEntryProgram P default
        operation).run (target, entries) = some entry) :
    entry ∈ entries ∧
      (higherClassMembershipProgram d default operation).run
        (entry.2.2, target) = true := by
  let flags := entryFlags P default operation target entries
  have hflags :
      (higherClassEntryFlagsProgram P default operation).run
        (target, entries) = flags := by
    exact higherClassEntryFlagsProgram_run P default
      operation target entries
  rw [higherClassFirstMatchingEntryProgram_run,
    hflags, firstOptionalValueForExistingKey_run]
    at hselected
  by_cases hidx : flags.idxOf true < flags.length
  · simp only [ite_eq_left hidx] at hselected
    have hlen : flags.length = entries.length := by
      simp [flags, entryFlags]
    have hentryIdx : flags.idxOf true < entries.length := by
      simpa only [hlen] using hidx
    rw [List.getElem?_eq_getElem hentryIdx] at hselected
    have heq : entries[flags.idxOf true] = entry :=
      Option.some.inj hselected
    have hflag := List.getElem_idxOf hidx
    have hflag' :
        (higherClassMembershipProgram d default
          operation).run
            (entries[flags.idxOf true].2.2, target) =
          true := by
      simpa only [flags, entryFlags, List.getElem_map]
        using hflag
    have hmem : entries[flags.idxOf true] ∈ entries :=
      List.getElem_mem hentryIdx
    rw [heq] at hflag' hmem
    exact ⟨hmem, hflag'⟩
  · simp only [ite_eq_right hidx] at hselected
    cases hselected

/-- A class-frame scan accepting any physical entry makes the
first-match result present. -/
theorem higherClassFirstMatchingEntryProgram_exists_of_hit
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : List (Fin d))
    (entries : List (SplitLocalClassEntry P))
    (entry : SplitLocalClassEntry P)
    (hmem : entry ∈ entries)
    (hhit : (higherClassMembershipProgram d default
      operation).run (entry.2.2, target) = true) :
    ∃ selected : SplitLocalClassEntry P,
      (higherClassFirstMatchingEntryProgram P default
        operation).run (target, entries) = some selected := by
  let flags := entryFlags P default operation target entries
  have htrue : true ∈ flags := by
    exact List.mem_map.mpr ⟨entry, hmem, hhit⟩
  have hidx : flags.idxOf true < flags.length :=
    List.idxOf_lt_length_iff.mpr htrue
  have hlen : flags.length = entries.length := by
    simp [flags, entryFlags]
  have hentryIdx : flags.idxOf true < entries.length := by
    simpa only [hlen] using hidx
  refine ⟨entries[flags.idxOf true], ?_⟩
  rw [higherClassFirstMatchingEntryProgram_run,
    higherClassEntryFlagsProgram_run,
    firstOptionalValueForExistingKey_run]
  change (if flags.idxOf true < flags.length then
    entries[flags.idxOf true]? else none) = _
  rw [ite_eq_left hidx, List.getElem?_eq_getElem hentryIdx]

/-- If every physical class frame rejects the target, the
first-match result is absent. -/
theorem higherClassFirstMatchingEntryProgram_none_of_no_hit
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : List (Fin d))
    (entries : List (SplitLocalClassEntry P))
    (hnoHit : ∀ entry ∈ entries,
      (higherClassMembershipProgram d default
        operation).run (entry.2.2, target) = false) :
    (higherClassFirstMatchingEntryProgram P default
      operation).run (target, entries) = none := by
  let flags := entryFlags P default operation target entries
  have hmissing : true ∉ flags := by
    intro htrue
    obtain ⟨entry, hmem, hflag⟩ :=
      List.mem_map.mp htrue
    have hfalse := hnoHit entry hmem
    simp only [hfalse] at hflag
    cases hflag
  rw [higherClassFirstMatchingEntryProgram_run,
    higherClassEntryFlagsProgram_run]
  exact firstOptionalValueForExistingKey_none_of_not_mem
    boolBitEncoding (splitLocalClassEntryEncoding P)
      true flags entries hmissing

end SymPlGH.Problem.CaiChen
