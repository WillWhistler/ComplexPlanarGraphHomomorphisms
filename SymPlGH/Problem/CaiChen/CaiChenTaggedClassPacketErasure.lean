module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassStateLabelFromWitness
public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalHigherClassSweep

/-!
# Erasing numeric tags from occupied class packets

The descending union printer takes untagged physical states. Tags
can be erased after empty class frames are removed: every retained
state contains a typed row whose unique label recovers its tag.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement

abbrev CaiChenTaggedClassPacketErasure.ClassState (d : ℕ) :=
  List Unit × List (List (Fin d))
open CaiChenTaggedClassPacketErasure
abbrev TaggedPacket {d : ℕ} (P : Presentation d) :=
  Fin d × (List P.K × ClassState d)

/-- A list of sound tagged class packets yields the exact untagged
packet hypotheses of the descending frame construction. Empty
classes are omitted, while every occupied class remains covered. -/
theorem taggedNonemptyPackets_properties
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (packet : LocalHigherRowPacket P f)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tagged : List (TaggedPacket P))
    (hentries : ∀ taggedEntry ∈ tagged,
      taggedEntry.2.1 =
        List.ofFn (packet.vector taggedEntry.1) ∧
      taggedEntry.2.2.1.length = n ∧
      (∀ row ∈ taggedEntry.2.2.2,
        row.length = n) ∧
      (∀ row ∈ taggedEntry.2.2.2,
        ∃ witness : Fin n → Fin d,
          List.ofFn witness = row ∧
            packet.label witness = some taggedEntry.1) ∧
      PreservesRelation operation
        (fun pre => packet.label pre =
          some taggedEntry.1) ∧
      MalTsevFrame
        (fun pre => packet.label pre =
          some taggedEntry.1)
        (fun pre => List.ofFn pre ∈
          taggedEntry.2.2.2))
    (hcover : ∀ (pre : Fin n → Fin d)
        (classId : Fin d),
      packet.label pre = some classId →
        ∃ taggedEntry ∈ tagged,
          taggedEntry.1 = classId) :
    let packets :=
      (tagged.filter fun entry =>
        !entry.2.2.2.isEmpty).map Prod.snd
    let classOf := classOfNonemptyFrameState
      P f packet fallback
    (∀ entry ∈ packets,
      entry.1 = List.ofFn (packet.vector
        (classOf entry.2)) ∧
      entry.2.1.length = n ∧
      (∀ row ∈ entry.2.2, row.length = n) ∧
      PreservesRelation operation
        (fun pre => packet.label pre =
          some (classOf entry.2)) ∧
      MalTsevFrame
        (fun pre => packet.label pre =
          some (classOf entry.2))
        (fun pre => List.ofFn pre ∈ entry.2.2)) ∧
    (∀ (pre : Fin n → Fin d) (classId : Fin d),
      packet.label pre = some classId →
        ∃ entry ∈ packets,
          classOf entry.2 = classId) := by
  let packets :=
    (tagged.filter fun entry =>
      !entry.2.2.2.isEmpty).map Prod.snd
  let classOf := classOfNonemptyFrameState
    P f packet fallback
  constructor
  · intro entry hentry
    obtain ⟨taggedEntry, hselected, rfl⟩ :=
      List.mem_map.mp hentry
    obtain ⟨htagged, hkeep⟩ :=
      List.mem_filter.mp hselected
    have hnonempty : taggedEntry.2.2.2 ≠ [] := by
      intro hempty
      simp [hempty] at hkeep
    have hprops := hentries taggedEntry htagged
    have hclass : classOf taggedEntry.2.2 =
        taggedEntry.1 :=
      classOfNonemptyFrameState_eq P f packet
        fallback taggedEntry.1 taggedEntry.2.2
        hnonempty hprops.2.2.2.1
    simpa only [classOf, hclass] using
      ⟨hprops.1, hprops.2.1,
        hprops.2.2.1, hprops.2.2.2.2.1,
        hprops.2.2.2.2.2⟩
  · intro pre classId hlabel
    obtain ⟨taggedEntry, htagged, htag⟩ :=
      hcover pre classId hlabel
    have hprops := hentries taggedEntry htagged
    have hfiber : packet.label pre =
        some taggedEntry.1 := by
      simpa only [htag] using hlabel
    obtain ⟨witness, hwitness⟩ :=
      hprops.2.2.2.2.2.nonempty_of_nonempty
        pre hfiber
    have hnonempty : taggedEntry.2.2.2 ≠ [] := by
      intro hempty
      rw [hempty] at hwitness
      simp at hwitness
    have hselected : taggedEntry ∈
        tagged.filter (fun entry =>
          !entry.2.2.2.isEmpty) :=
      List.mem_filter.mpr
        ⟨htagged, by simp [hnonempty]⟩
    refine ⟨taggedEntry.2,
      List.mem_map.mpr
        ⟨taggedEntry, hselected, rfl⟩, ?_⟩
    exact (classOfNonemptyFrameState_eq
      P f packet fallback taggedEntry.1
      taggedEntry.2.2 hnonempty
      hprops.2.2.2.1).trans htag

private theorem flatMap_length_le_of_each
    {α β : Type} (entries : List α)
    (rows : α → List β) (bound : ℕ)
    (hbound : ∀ entry ∈ entries,
      (rows entry).length ≤ bound) :
    (entries.flatMap rows).length ≤
      entries.length * bound := by
  induction entries with
  | nil => simp
  | cons entry rest ih =>
      have hentry := hbound entry (by simp)
      have hrest : ∀ e ∈ rest,
          (rows e).length ≤ bound := by
        intro e he
        exact hbound e (by simp [he])
      have htail := ih hrest
      simp only [List.flatMap_cons,
        List.length_append, List.length_cons]
      rw [Nat.add_mul]
      omega

/-- Erasing empty classes cannot increase the total number of
printed constituent-frame rows. The bound is linear in the number
of tagged classes and each class's row budget. -/
theorem taggedNonemptyPackets_rowCount_le
    {d : ℕ} (P : Presentation d)
    (tagged : List (TaggedPacket P))
    (bound : ℕ)
    (hbound : ∀ entry ∈ tagged,
      entry.2.2.2.length ≤ bound) :
    (((tagged.filter fun entry =>
        !entry.2.2.2.isEmpty).map Prod.snd).flatMap
          (fun entry => entry.2.2)).length ≤
      tagged.length * bound := by
  let selected := tagged.filter fun entry =>
    !entry.2.2.2.isEmpty
  have hselected : ∀ entry ∈ selected,
      entry.2.2.2.length ≤ bound := by
    intro entry hentry
    exact hbound entry (List.mem_filter.mp hentry).1
  have hflat := flatMap_length_le_of_each
    selected (fun entry => entry.2.2.2)
      bound hselected
  have hlength : selected.length ≤ tagged.length :=
    List.length_filter_le _ _
  simpa only [List.flatMap_map] using
    hflat.trans (Nat.mul_le_mul_right bound hlength)

end SymPlGH.Problem.CaiChen
