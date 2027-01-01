module

public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketSelection
public import SymPlGH.Problem.CaiChen.CaiChenLocalHigherRowPacket

/-!
# Correctness resources for physical higher-class selection

Each tagged physical entry carries the class's field row and a
complete preserved Mal'tsev frame. The family covers every occupied
class. These resources are supplied by the completed higher split.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Complete physical tagged entries for one higher marginal. The
nonzero representative premise is stated on occupied classes only. -/
def IsPhysicalHigherClassEntryFamily
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (packet : LocalHigherRowPacket P f)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (entries : List (SplitLocalClassEntry P)) : Prop :=
  (∀ entry ∈ entries,
    entry.2.1 = List.ofFn (packet.vector entry.1) ∧
    entry.2.2.1.length = n ∧
    (∀ row ∈ entry.2.2.2, row.length = n) ∧
    PreservesRelation operation
      (fun pre => packet.label pre = some entry.1) ∧
    MalTsevFrame
      (fun pre => packet.label pre = some entry.1)
      (fun pre => List.ofFn pre ∈ entry.2.2.2)) ∧
  (∀ (pre : Fin n → Fin d) (classId : Fin d),
    packet.label pre = some classId →
      ∃ entry ∈ entries, entry.1 = classId) ∧
  (∀ (pre : Fin n → Fin d) (classId : Fin d),
    packet.label pre = some classId →
      packet.vector classId ≠ 0)

/-- The physical class-frame scan agrees with this higher packet's
unique optional class label. -/
theorem higherClassMembershipProgram_label_iff
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (packet : LocalHigherRowPacket P f)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (entries : List (SplitLocalClassEntry P))
    (hentries : IsPhysicalHigherClassEntryFamily
      P f packet operation entries)
    (target : Fin n → Fin d)
    (entry : SplitLocalClassEntry P)
    (hmem : entry ∈ entries) :
    (higherClassMembershipProgram d default operation).run
      (entry.2.2, List.ofFn target) = true ↔
      packet.label target = some entry.1 := by
  obtain ⟨_, hlen, hrows, hpreserves, hframe⟩ :=
    hentries.1 entry hmem
  exact higherClassMembershipProgram_physical_eq_true_iff
    default operation hmalTsev
      (fun pre => packet.label pre = some entry.1)
      entry.2.2.1 hlen entry.2.2.2 hrows
      hframe hpreserves target

/-- An absent higher class label makes every physical frame reject
the queried prefix. -/
theorem higherClassFirstMatchingEntry_none_of_label_none
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (packet : LocalHigherRowPacket P f)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (entries : List (SplitLocalClassEntry P))
    (hentries : IsPhysicalHigherClassEntryFamily
      P f packet operation entries)
    (target : Fin n → Fin d)
    (hlabel : packet.label target = none) :
    (higherClassFirstMatchingEntryProgram P default
      operation).run (List.ofFn target, entries) = none := by
  apply higherClassFirstMatchingEntryProgram_none_of_no_hit
  intro entry hmem
  have hscan := higherClassMembershipProgram_label_iff
    P f packet default operation hmalTsev entries
      hentries target entry hmem
  cases h : (higherClassMembershipProgram d default
      operation).run (entry.2.2, List.ofFn target)
  · rfl
  · have hsome := hscan.mp h
    rw [hlabel] at hsome
    cases hsome

/-- A supported higher class has a selected physical entry, and
that entry carries precisely the same numeric class name. -/
theorem higherClassFirstMatchingEntry_some_of_label_some
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (packet : LocalHigherRowPacket P f)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (entries : List (SplitLocalClassEntry P))
    (hentries : IsPhysicalHigherClassEntryFamily
      P f packet operation entries)
    (target : Fin n → Fin d)
    (classId : Fin d)
    (hlabel : packet.label target = some classId) :
    ∃ selected : SplitLocalClassEntry P,
      (higherClassFirstMatchingEntryProgram P default
        operation).run (List.ofFn target, entries) =
          some selected ∧
      selected ∈ entries ∧ selected.1 = classId := by
  obtain ⟨entry, hmem, hclass⟩ :=
    hentries.2.1 target classId hlabel
  have hhit :
      (higherClassMembershipProgram d default operation).run
        (entry.2.2, List.ofFn target) = true := by
    apply (higherClassMembershipProgram_label_iff
      P f packet default operation hmalTsev entries
        hentries target entry hmem).2
    rw [hclass]
    exact hlabel
  obtain ⟨selected, hselected⟩ :=
    higherClassFirstMatchingEntryProgram_exists_of_hit
      P default operation (List.ofFn target) entries
        entry hmem hhit
  obtain ⟨hselectedMem, hselectedHit⟩ :=
    higherClassFirstMatchingEntryProgram_some_sound
      P default operation (List.ofFn target) entries
        selected hselected
  have hselectedLabel :=
    (higherClassMembershipProgram_label_iff
      P f packet default operation hmalTsev entries
        hentries target selected hselectedMem).1
          hselectedHit
  have hsame : selected.1 = classId := by
    exact Option.some.inj (hselectedLabel.symm.trans hlabel)
  exact ⟨selected, hselected, hselectedMem, hsame⟩

end SymPlGH.Problem.CaiChen
