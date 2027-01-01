module

public import SymPlGH.Paper.Section14RecordMoveWLPRecFacts
public import SymPlGH.Paper.Section14RecordNormItems

/-!
# The legs of the entries of the face beyond after the move (Lemma 14.11)

In the face beyond the leg of `P_z`, the entry of `P_z` is the items `S` of its stretch, the far side of `U` and the
rest; no other item of the face is the far side of `U` (the items are keyed), so dropping the far side keeps every
other entry, and the entry of `P_z` after the move is `S`, the new items and the rest. With the legs of `S` the fringe
legs of the edge, of the far side the second sides of the stack, and of the new items the new names of the interval
and the legs of the decoder, the entries keep their legs or read the new legs where they read the second sides
(`wlp_beyond_entry_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **A block of one entry of a keyed list of entries** is in no other entry and not elsewhere in its entry. -/
theorem entries_block_apart (X : List (List RItem)) (i : ℕ) (hi : i < X.length) (S far rest : List RItem)
    (hX : X[i] = S ++ far ++ rest) (hnd : (X.flatten.map RItem.keySide).Nodup) :
    (∀ (k : ℕ) (hk : k < X.length), k ≠ i → ∀ it ∈ X[k], ∀ it' ∈ far, it.keySide ≠ it'.keySide) ∧
      ∀ it ∈ S ++ rest, ∀ it' ∈ far, it.keySide ≠ it'.keySide := by
  have hsplit : X = X.take i ++ X[i] :: X.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i X]
    rw [List.drop_eq_getElem_cons hi]
  have hfl : X.flatten = (X.take i).flatten ++ (S ++ far ++ rest) ++ (X.drop (i + 1)).flatten := by
    conv_lhs => rw [hsplit]
    rw [hX]; simp
  rw [hfl] at hnd
  simp only [List.map_append, List.nodup_append, List.mem_append, List.mem_map] at hnd
  obtain ⟨⟨hA, ⟨⟨hS, hF, hSF⟩, hR, hSFR⟩, hAX⟩, hB, hAXB⟩ := hnd
  have farA : ∀ it ∈ (X.take i).flatten, ∀ it' ∈ far, it.keySide ≠ it'.keySide := fun it hit it' hit' e =>
    hAX _ ⟨it, hit, rfl⟩ _ (.inl (.inr ⟨it', hit', rfl⟩)) e
  have farB : ∀ it ∈ (X.drop (i + 1)).flatten, ∀ it' ∈ far, it.keySide ≠ it'.keySide := fun it hit it' hit' e =>
    hAXB _ (.inr (.inl (.inr ⟨it', hit', rfl⟩))) _ ⟨it, hit, rfl⟩ e.symm
  refine ⟨fun k hk hki it hit it' hit' => ?_, fun it hit it' hit' e => ?_⟩
  · rcases Nat.lt_or_gt_of_ne hki with h | h
    · refine farA it (List.mem_flatten.mpr ⟨X[k], ?_, hit⟩) it' hit'
      rw [List.mem_iff_getElem]
      exact ⟨k, by simp; omega, by simp [List.getElem_take]⟩
    · refine farB it (List.mem_flatten.mpr ⟨X[k], ?_, hit⟩) it' hit'
      rw [List.mem_iff_getElem]
      exact ⟨k - (i + 1), by simp; omega, by simp [List.getElem_drop]; congr 1; omega⟩
  · rcases List.mem_append.mp hit with h | h
    · exact hSF _ ⟨it, h, rfl⟩ _ ⟨it', hit', rfl⟩ e
    · exact hSFR _ (.inr ⟨it', hit', rfl⟩) _ ⟨it, h, rfl⟩ e.symm

/-- The far side of `U` is dropped from a list without its key and side. -/
theorem dropSide_free_far {U : Option (ℕ × ℕ × Bool)} {l : List RItem}
    (h : ∀ it ∈ l, ∀ it' ∈ leafFar U, it.keySide ≠ it'.keySide) : dropSide U true l = l := by
  refine dropSide_of_free fun it hit k p inv hU e => ?_
  subst hU
  exact h it hit ⟨k, some true, p⟩ (by simp [leafFar]) (by simpa [RItem.keySide] using e)

/-- **The entries of the face beyond after the move keep their legs, or read the new legs.** -/
theorem wlp_beyond_entry_legs (X : List (List RItem)) (i : ℕ) (hi : i < X.length) (U : Option (ℕ × ℕ × Bool))
    (S rest new : List RItem) (hX : X[i] = S ++ leafFar U ++ rest)
    (hnd : (X.flatten.map RItem.keySide).Nodup)
    (φ φ' : List RItem → List ℕ) (hφ : ∀ a b, φ (a ++ b) = φ a ++ φ b) (hφ' : ∀ a b, φ' (a ++ b) = φ' a ++ φ' b)
    (hold : ∀ l : List RItem, (∃ its ∈ X, ∀ it ∈ l, it ∈ its) → φ' l = φ l)
    (Fl ss nl : List ℕ) (hS : φ S = Fl) (hfar : φ (leafFar U) = ss) (hnew : φ' new = nl) :
    (∀ (k : ℕ) (hk : k < X.length), k ≠ i → φ' (dropSide U true X[k]) = φ X[k]) ∧
      ∃ Rest, φ X[i] = Fl ++ ss ++ Rest ∧
        φ' ((fun l => l.take S.length ++ new ++ l.drop S.length) (dropSide U true X[i])) = Fl ++ nl ++ Rest := by
  obtain ⟨hoffk, hin⟩ := entries_block_apart X i hi S (leafFar U) rest hX hnd
  refine ⟨fun k hk hki => ?_, φ rest, ?_, ?_⟩
  · rw [dropSide_free_far (hoffk k hk hki)]
    exact hold _ ⟨X[k], List.getElem_mem hk, fun _ h => h⟩
  · rw [hX, hφ, hφ, hS, hfar]
  · have hdrop : dropSide U true X[i] = S ++ rest := by
      rw [hX, dropSide_app, dropSide_app, dropSide_far, List.append_nil,
        dropSide_free_far (fun it h => hin it (List.mem_append_left _ h)),
        dropSide_free_far (fun it h => hin it (List.mem_append_right _ h))]
    simp only
    rw [hdrop, List.take_left' rfl, List.drop_left' rfl, hφ', hφ', hnew,
      hold S ⟨X[i], List.getElem_mem hi, fun it h => by rw [hX]; simp [h]⟩,
      hold rest ⟨X[i], List.getElem_mem hi, fun it h => by rw [hX]; simp [h]⟩, hS]

end SymPlGH.Paper.Section14Record
