module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvKeys
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeReading
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivShape
public import SymPlGH.Paper.Section14RecordMoveM2FacesReroot

/-!
# The readings after the re-rooting are keyed (Lemma 14.8, Lemma 14.40)

The re-rooting renames the keys of the sides on the two paths to fresh keys above the key bound and leaves the others
(`relabel`); it keeps the keys and sides of the items of a face apart (`relabel_vacPair_inj`). So in every face after
the re-rooting each side is read at one interval of the reading (`m2Relab_keyed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **Each side is read at one interval of a reading** whose items have distinct keys and sides. -/
theorem itemSlots_keyed_nd (r : Record) : ∀ (l : List RItem), (l.map RItem.vacPair).Nodup → ∀ κ c : ℕ, ∃ b : ℕ,
    ∀ j k : ℕ, (Record.itemSlots Cat r l)[j]? = some (κ, c, k) → j = b + k
  | [], _, κ, c => ⟨0, fun j k h => by simp [Record.itemSlots] at h⟩
  | it :: l, hnd, κ, c => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨b, hb⟩ := itemSlots_keyed_nd r l hnd.2 κ c
    have hblock : ∀ j k : ℕ, ((List.range (Record.itemLen Cat r it.node)).map fun k => (it.key, it.sideCode, k))[j]? =
        some (κ, c, k) → it.key = κ ∧ it.sideCode = c ∧ j = k := by
      intro j k h
      rw [List.getElem?_map] at h
      by_cases hj : j < Record.itemLen Cat r it.node
      · rw [List.getElem?_range hj] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1, h.2.1, h.2.2⟩
      · rw [List.getElem?_eq_none (by simpa using hj)] at h
        cases h
    have hside : ∀ {a a' : RItem}, a.key = a'.key → a.sideCode = a'.sideCode → a.vacPair = a'.vacPair := by
      intro a a' h1 h2
      simp only [RItem.vacPair, Prod.mk.injEq]
      refine ⟨h1, ?_⟩
      unfold RItem.sideCode at h2
      rcases ha : a.side with _ | _ | _ <;> rcases ha' : a'.side with _ | _ | _ <;> simp only [ha, ha'] at h2 <;>
        first | rfl | (simp [nearSide, farSide, readSide] at h2)
    have hrest : ∀ j k : ℕ, (Record.itemSlots Cat r l)[j]? = some (κ, c, k) → it.key = κ → it.sideCode = c → False := by
      intro j k h hk hc
      have hm := List.mem_of_getElem? h
      simp only [Record.itemSlots, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at hm
      obtain ⟨it', hit', k', -, e1, e2, -⟩ := hm
      exact hnd.1 (List.mem_map.mpr ⟨it', hit', (hside (hk.trans e1.symm) (hc.trans e2.symm)).symm⟩)
    have hlen : (Record.itemSlots Cat r (it :: l)) =
        ((List.range (Record.itemLen Cat r it.node)).map fun k => (it.key, it.sideCode, k)) ++
          Record.itemSlots Cat r l := by simp [Record.itemSlots]
    by_cases hkc : it.key = κ ∧ it.sideCode = c
    · refine ⟨0, fun j k h => ?_⟩
      rw [hlen] at h
      by_cases hj : j < (List.range (Record.itemLen Cat r it.node)).length
      · rw [List.getElem?_append_left (by simpa using hj)] at h
        have := (hblock j k h).2.2; omega
      · rw [List.getElem?_append_right (by simpa using hj)] at h
        exact (hrest _ k h hkc.1 hkc.2).elim
    · refine ⟨Record.itemLen Cat r it.node + b, fun j k h => ?_⟩
      rw [hlen] at h
      by_cases hj : j < (List.range (Record.itemLen Cat r it.node)).length
      · rw [List.getElem?_append_left (by simpa using hj)] at h
        obtain ⟨e1, e2, -⟩ := hblock j k h
        exact (hkc ⟨e1, e2⟩).elim
      · rw [List.getElem?_append_right (by simpa using hj)] at h
        have := hb _ k (by simpa using h)
        simp at hj this; omega

/-- **The re-rooting keeps keys and sides apart** among items with keys below the bound. -/
theorem relabel_vacPair_inj {B : ℕ} {N : List ℕ} {a b : RItem} (ha : a.key < B) (hb : b.key < B)
    (h : (relabel B N a).vacPair = (relabel B N b).vacPair) : a.vacPair = b.vacPair := by
  unfold relabel at h
  split_ifs at h with h1 h2 h2
  · simp only [RItem.vacPair, Prod.mk.injEq] at h ⊢
    refine ⟨by omega, ?_⟩
    obtain ⟨-, h⟩ := h
    cases ea : a.side <;> cases eb : b.side <;> simp [ea, eb] at h ⊢
    exact h
  · simp only [RItem.vacPair, Prod.mk.injEq] at h; omega
  · simp only [RItem.vacPair, Prod.mk.injEq] at h; omega
  · exact h

theorem mem_faceReading {f : List ℕ × List (List RItem) × ℕ} {it : RItem} (h : it ∈ Record.faceReading f) :
    ∃ its ∈ f.2.1, it ∈ its := by
  unfold Record.faceReading at h
  obtain ⟨its, h1, h2⟩ := List.mem_flatten.mp h
  exact ⟨its, List.mem_reverse.mp h1, h2⟩

/-- **After the re-rooting, each side is read at one interval of a reading.** -/
theorem m2Relab_keyed {v : Record} {d : ℕ} (hk : v.ItemsKeyed) :
    ∀ g < (v.m2Relab d).faces.length, ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (v.m2Relab d) g)[j]? = some (κ, c, k) → j = b + k := by
  intro g hg κ c
  have hg' : g < v.faces.length := by rwa [m2Relab_faces_length] at hg
  rw [readingSlots_eq_itemSlots, m2Relab_faceReading_map hg']
  refine itemSlots_keyed_nd _ _ ?_ κ c
  have hnd := vac_pairs_face hk (List.getElem_mem hg')
  rw [List.map_map]
  have hlt : ∀ it ∈ Record.faceReading (v.faces[g]), it.key < v.keyBound := fun it hit => by
    obtain ⟨its, h1, h2⟩ := mem_faceReading hit
    exact itemKey_lt_keyBound (List.getElem_mem hg') h1 h2
  refine (hnd.of_map _).map_on fun a ha b hb e => ?_
  exact List.inj_on_of_nodup_map hnd ha hb (relabel_vacPair_inj (hlt a ha) (hlt b hb) e)

end SymPlGH.Paper.Section14Record
