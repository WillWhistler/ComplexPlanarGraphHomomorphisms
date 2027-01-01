module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlotTrack
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeOpt

/-!
# The letters of a reading paired with the letters of a target (Theorem 14.10, `The diagram`)

The letters of a reading and the letters of the old diagram that a target reads go through the steps of the merged
content together: the pairs of the two lists pass through a rotation (`zip_rotate_eq`), a juxtaposition and a
closing (`zip_closeOTgt`). A pair survives a closing of the two items `a b` unless its letter is a letter of `a` or
`b` (`mem_closeOTgt_zip`), and every pair after a closing was a pair before it. The letters of a list of items whose
keyed sides are distinct are distinct (`itemSlots_nodup`), so a letter of a reading names one pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-! ## Pairs of two lists -/

theorem zip_take_eq {α β : Type} (l : List α) (m : List β) (n : ℕ) : (l.zip m).take n = (l.take n).zip (m.take n) := by
  simp only [List.zip_eq_zipWith, List.take_zipWith]

theorem zip_drop_eq {α β : Type} (l : List α) (m : List β) (n : ℕ) : (l.zip m).drop n = (l.drop n).zip (m.drop n) := by
  simp only [List.zip_eq_zipWith, List.drop_zipWith]

theorem zip_rotate_eq {α β : Type} {l : List α} {m : List β} (h : l.length = m.length) (n : ℕ) :
    (l.zip m).rotate n = (l.rotate n).zip (m.rotate n) := by
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod,
    List.rotate_eq_drop_append_take_mod, List.length_zip, h, Nat.min_self, zip_take_eq, zip_drop_eq,
    List.zip_append (by simp [h])]

theorem zip_closeOTgt {α β : Type} {l : List α} {m : List β} (h : l.length = m.length)
    (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) :
    closeOTgt Cat ws o (l.zip m) = (closeOTgt Cat ws o l).zip (closeOTgt Cat ws o m) := by
  cases o with
  | none => rfl
  | some t =>
    simp only [closeOTgt]
    rw [zip_take_eq, zip_drop_eq, List.zip_append (by simp [h])]

theorem length_closeOTgt_eq {α β : Type} {l : List α} {m : List β} (h : l.length = m.length)
    (o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) :
    (closeOTgt Cat ws o l).length = (closeOTgt Cat ws o m).length := by
  cases o with
  | none => exact h
  | some t => simp only [closeOTgt, List.length_append, List.length_take, List.length_drop, h]

theorem mem_of_mem_closeOTgt {α : Type} {l : List α} {o : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))}
    {z : α} (h : z ∈ closeOTgt Cat ws o l) : z ∈ l := by
  cases o with
  | none => exact h
  | some t =>
    rcases List.mem_append.mp h with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h

/-! ## The letters of a list of items -/

theorem key_of_mem_itemSlots {r : Record} {l : List RItem} {s : ℕ × ℕ × ℕ} (h : s ∈ Record.itemSlots Cat r l) :
    ∃ it ∈ l, s.1 = it.key := by
  obtain ⟨it, hit, hs⟩ := List.mem_flatMap.mp h
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hs
  exact ⟨it, hit, rfl⟩

theorem sideCode_inj {a b : RItem} (h : a.sideCode = b.sideCode) : a.side = b.side := by
  unfold RItem.sideCode at h
  rcases ha : a.side with _ | _ | _ <;> rcases hb : b.side with _ | _ | _ <;> simp_all [nearSide, farSide, readSide]

/-- **The letters of a list of items with distinct keyed sides are distinct.** -/
theorem itemSlots_nodup (r : Record) : ∀ {l : List RItem}, (l.map fun it => (it.key, it.side)).Nodup →
    (Record.itemSlots Cat r l).Nodup
  | [], _ => List.nodup_nil
  | it :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    rw [show Record.itemSlots Cat r (it :: l) = Record.itemSlots Cat r [it] ++ Record.itemSlots Cat r l by
      rw [← itemSlots_append]; rfl]
    refine List.nodup_append.mpr ⟨?_, itemSlots_nodup r h.2, fun a ha b hb hab => ?_⟩
    · simp only [Record.itemSlots, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact (List.nodup_range).map fun x y hxy => by simpa using hxy
    · subst hab
      simp only [Record.itemSlots, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map] at ha
      obtain ⟨k, -, rfl⟩ := ha
      obtain ⟨it', hit', hs⟩ := List.mem_flatMap.mp hb
      obtain ⟨k', -, he⟩ := List.mem_map.mp hs
      simp only [Prod.mk.injEq] at he
      exact h.1 (List.mem_map.mpr ⟨it', hit', by rw [he.1, sideCode_inj he.2.1]⟩)

/-- **A pair survives a closing of the two items `a b` unless its letter is one of theirs.** -/
theorem mem_closeOTgt_zip {β : Type} {r : Record} {X₁ X₂ : List RItem} {a b : RItem} {T : List β}
    {t : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)}
    (hl : (Record.itemSlots Cat r (X₁ ++ a :: b :: X₂)).length = T.length)
    (hA : Cat.pLen ws t.1 = (Record.itemSlots Cat r X₁).length)
    (hM : 2 * Cat.plen ws t.2.1 = (Record.itemSlots Cat r [a, b]).length)
    {z : (ℕ × ℕ × ℕ) × β} (hz : z ∈ (Record.itemSlots Cat r (X₁ ++ a :: b :: X₂)).zip T)
    (hka : z.1.1 ≠ a.key) (hkb : z.1.1 ≠ b.key) :
    z ∈ closeOTgt Cat ws (some t) ((Record.itemSlots Cat r (X₁ ++ a :: b :: X₂)).zip T) := by
  obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem hz
  simp only [closeOTgt]
  set Z := (Record.itemSlots Cat r (X₁ ++ a :: b :: X₂)).zip T with hZ
  have hlen : Z.length = (Record.itemSlots Cat r (X₁ ++ a :: b :: X₂)).length := by
    rw [hZ, List.length_zip, hl, Nat.min_self]
  by_cases h1 : i < Cat.pLen ws t.1
  · refine List.mem_append_left _ (List.mem_iff_getElem.mpr ⟨i, by simp [h1, hi], ?_⟩)
    rw [List.getElem_take]; exact hzi
  by_cases h2 : Cat.pLen ws t.1 + 2 * Cat.plen ws t.2.1 ≤ i
  · refine List.mem_append_right _ (List.mem_iff_getElem.mpr ⟨i - (Cat.pLen ws t.1 + 2 * Cat.plen ws t.2.1),
      by simp; omega, ?_⟩)
    rw [List.getElem_drop]
    have e : Cat.pLen ws t.1 + 2 * Cat.plen ws t.2.1 + (i - (Cat.pLen ws t.1 + 2 * Cat.plen ws t.2.1)) = i := by omega
    simp only [e]; exact hzi
  exfalso
  have hfst : z.1 = (Record.itemSlots Cat r (X₁ ++ a :: b :: X₂))[i]'(by omega) := by
    rw [← hzi, List.getElem_zip]
  have hmid : z.1 ∈ Record.itemSlots Cat r [a, b] := by
    have e : X₁ ++ a :: b :: X₂ = X₁ ++ ([a, b] ++ X₂) := by simp
    have hget : (Record.itemSlots Cat r (X₁ ++ a :: b :: X₂))[i]? =
        (Record.itemSlots Cat r [a, b])[i - (Record.itemSlots Cat r X₁).length]? := by
      rw [e, itemSlots_append, itemSlots_append, List.getElem?_append_right (by omega),
        List.getElem?_append_left (by omega)]
    rw [hfst]
    exact List.mem_of_getElem? (by rw [← hget, List.getElem?_eq_getElem])
  obtain ⟨it, hit, hk⟩ := key_of_mem_itemSlots hmid
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl
  · exact hka hk
  · exact hkb hk

end SymPlGH.Paper.Section14Record
