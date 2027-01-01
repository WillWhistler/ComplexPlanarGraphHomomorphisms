module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunStart

/-!
# Counting the items of the entries after the contraction (proof of Lemma 14.23)

An item is counted by its key and its side (`RItem.kside`). The entries of the surviving darts of a face after the
contraction, before the steps of the normal form, count at most the old entries of the surviving darts (with the
items of `R (L z)` after its stretch at `L b`), the far side of the new crossing at `L b`, and the moved interval with
the near side of the new crossing at `ra` (`count_m2Entry_flatMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The key and the side of an item. -/
def RItem.kside (it : RItem) : ℕ × Option Bool := (it.key, it.side)

/-- The number of items of a list with a key and a side. -/
def ksCount (v : ℕ × Option Bool) (l : List RItem) : ℕ := (l.map RItem.kside).count v

theorem ksCount_append (v : ℕ × Option Bool) (a b : List RItem) : ksCount v (a ++ b) = ksCount v a + ksCount v b := by
  simp [ksCount, List.count_append]

theorem ksCount_nil (v : ℕ × Option Bool) : ksCount v [] = 0 := rfl

theorem ksCount_take_drop (v : ℕ × Option Bool) (n : ℕ) (l : List RItem) :
    ksCount v (l.take n) + ksCount v (l.drop n) = ksCount v l := by
  rw [← ksCount_append, List.take_append_drop]

theorem ksCount_flatMap_cons {α : Type} (v : ℕ × Option Bool) (g : α → List RItem) (x : α) (l : List α) :
    ksCount v ((x :: l).flatMap g) = ksCount v (g x) + ksCount v (l.flatMap g) := by
  rw [List.flatMap_cons, ksCount_append]

/-- **The count of one entry after the contraction**: the old entry, with the far side and the rest of `R (L z)` at
`L b`, and the moved interval and the near side at `ra`. -/
theorem ksCount_m2Entry (v : ℕ × Option Bool) (old : ℕ → List RItem) (Lb rc ra na nc : ℕ) (moved : List RItem)
    (K₀ Y i : ℕ) : ksCount v (m2Entry old Lb rc ra na nc moved K₀ Y i) =
      ksCount v (old i) + (if i = Lb then ksCount v [⟨K₀, some true, Y⟩] + ksCount v ((old rc).drop nc) else 0) +
        (if i = ra then ksCount v moved + ksCount v [⟨K₀, some false, Y⟩] else 0) := by
  unfold m2Entry
  dsimp only
  have hb : ksCount v (if i = Lb then old Lb ++ [⟨K₀, some true, Y⟩] ++ (old rc).drop nc else old i) =
      ksCount v (old i) + (if i = Lb then ksCount v [⟨K₀, some true, Y⟩] + ksCount v ((old rc).drop nc) else 0) := by
    split
    · rename_i h; subst h; simp only [ksCount_append]; omega
    · simp
  split
  · rename_i h
    have := ksCount_take_drop v na (if i = Lb then old Lb ++ [⟨K₀, some true, Y⟩] ++ (old rc).drop nc else old i)
    simp only [ksCount_append, if_pos h] at this ⊢
    rw [hb] at this
    omega
  · rename_i h
    rw [hb, Nat.add_zero]

/-- **The count of the entries of a list of distinct darts after the contraction.** -/
theorem ksCount_m2Entry_flatMap (v : ℕ × Option Bool) (old : ℕ → List RItem) (Lb rc ra na nc : ℕ)
    (moved : List RItem) (K₀ Y : ℕ) : ∀ (L : List ℕ), L.Nodup →
    ksCount v (L.flatMap (m2Entry old Lb rc ra na nc moved K₀ Y)) =
      ksCount v (L.flatMap old) +
        (if Lb ∈ L then ksCount v [⟨K₀, some true, Y⟩] + ksCount v ((old rc).drop nc) else 0) +
        (if ra ∈ L then ksCount v moved + ksCount v [⟨K₀, some false, Y⟩] else 0)
  | [], _ => by simp [ksCount]
  | i :: L, hL => by
    rw [List.nodup_cons] at hL
    rw [ksCount_flatMap_cons, ksCount_flatMap_cons, ksCount_m2Entry, ksCount_m2Entry_flatMap v old Lb rc ra na nc
      moved K₀ Y L hL.2]
    by_cases h1 : i = Lb <;> by_cases h2 : i = ra
    · subst h1; subst h2
      simp only [↓reduceIte, List.mem_cons, true_or, hL.1, false_or]; omega
    · subst h1
      have : ra ∈ i :: L ↔ ra ∈ L := by simp [Ne.symm h2]
      simp only [↓reduceIte, h2, List.mem_cons, true_or, hL.1, this]
      split <;> omega
    · subst h2
      have : Lb ∈ i :: L ↔ Lb ∈ L := by simp [Ne.symm h1]
      simp only [↓reduceIte, h1, List.mem_cons, true_or, hL.1, this]
      split <;> omega
    · have e1 : Lb ∈ i :: L ↔ Lb ∈ L := by simp [Ne.symm h1]
      have e2 : ra ∈ i :: L ↔ ra ∈ L := by simp [Ne.symm h2]
      simp only [h1, h2, ↓reduceIte, e1, e2]
      omega

/-! ## Entries of distinct darts -/

/-- **The entries of a face, dart by dart.** -/
theorem map_faceItems_entries {f : List ℕ × List (List RItem) × ℕ} (hnd : f.1.Nodup) (hlen : f.2.1.length = f.1.length) :
    f.1.map (faceItems f) = f.2.1 := by
  refine List.ext_getElem (by simp [hlen]) fun k h₁ h₂ => ?_
  simp only [List.getElem_map, faceItems]
  rw [List.Nodup.idxOf_getElem hnd k (by simpa using h₁)]
  exact List.getD_eq_getElem _ _ h₂

/-- The entry of a dart off the face is empty. -/
theorem faceItems_of_not_mem {f : List ℕ × List (List RItem) × ℕ} (hlen : f.2.1.length = f.1.length) {i : ℕ}
    (hi : i ∉ f.1) : faceItems f i = [] := by
  unfold faceItems
  rw [List.idxOf_eq_length hi, List.getD_eq_default _ _ (by omega)]

theorem ksCount_filter_le {g : ℕ → List RItem} (v : ℕ × Option Bool) (p : ℕ → Bool) :
    ∀ L : List ℕ, ksCount v ((L.filter p).flatMap g) ≤ ksCount v (L.flatMap g)
  | [] => le_refl _
  | y :: L => by
    have ih := ksCount_filter_le (g := g) v p L
    rw [ksCount_flatMap_cons, List.filter_cons]
    split
    · rw [ksCount_flatMap_cons]; omega
    · omega

theorem ksCount_drop_le (v : ℕ × Option Bool) (n : ℕ) (l : List RItem) : ksCount v (l.drop n) ≤ ksCount v l := by
  have := ksCount_take_drop v n l; omega

/-- **The surviving entries and one more entry are counted at most as all entries.** -/
theorem ksCount_filter_add {g : ℕ → List RItem} (v : ℕ × Option Bool) (p : ℕ → Bool) :
    ∀ (L : List ℕ), L.Nodup → ∀ x ∈ L, p x = false →
      ksCount v ((L.filter p).flatMap g) + ksCount v (g x) ≤ ksCount v (L.flatMap g)
  | [], _, x, hx, _ => by simp at hx
  | y :: L, hL, x, hx, hp => by
    rw [List.nodup_cons] at hL
    rw [ksCount_flatMap_cons, List.filter_cons]
    by_cases hy : y = x
    · subst hy
      rw [if_neg (by simp [hp])]
      have := ksCount_filter_le (g := g) v p L
      omega
    · have hx' : x ∈ L := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h.symm hy
        · exact h
      have ih := ksCount_filter_add (g := g) v p L hL.2 x hx' hp
      split
      · rw [ksCount_flatMap_cons]; omega
      · omega

end SymPlGH.Paper.Section14Record
