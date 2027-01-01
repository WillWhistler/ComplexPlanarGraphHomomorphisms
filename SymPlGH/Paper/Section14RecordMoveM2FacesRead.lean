module

public import SymPlGH.Paper.Section14RecordDenotes
public import SymPlGH.Decision.Even.Open.StateNorm

/-!
# The reading of a face from the entries of its darts (Lemma 14.23)

The reading of a white face runs against the walk through the entries of its darts. When the entry of every dart of
a face of a record (with the dart before it) is the list of legs of its items, the reading of the face listed by the
darts of the record is the list of legs of the reading of the record's face (`reading_of_entries`), and listed from
any other dart it is that list rotated (`reading_rotate_of_entries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {Dt : Type} (dc : Deco Dt)

/-- **The chain of a run of darts** is the list of the entries of its darts, each with the dart before it, read
backwards. -/
theorem Deco.chain_eq_entries : ∀ (p : Dt) (L : List Dt),
    dc.chain p L = ((L.zip (p :: L.dropLast)).map fun ww => dc.entry ww.1 ww.2).reverse.flatten
  | _, [] => rfl
  | p, w :: ws => by
    have e : (w :: ws).zip (p :: (w :: ws).dropLast) = (w, p) :: ws.zip (w :: ws.dropLast) := by
      cases ws with
      | nil => rfl
      | cons x xs => rfl
    rw [e]
    show dc.chain w ws ++ dc.entry w p = _
    rw [Deco.chain_eq_entries w ws]
    cases ws with
    | nil => simp
    | cons x xs => simp

/-- The list rotated by one less than its length puts its last element first. -/
theorem rotate_length_sub_one {α : Type} : ∀ (L : List α) (g : α), L.getLast? = some g →
    L.rotate (L.length - 1) = g :: L.dropLast := by
  intro L g hg
  have hne : L ≠ [] := by rintro rfl; simp at hg
  obtain ⟨L', x, rfl⟩ := List.eq_nil_or_concat L |>.resolve_left hne
  simp only [List.concat_eq_append] at hg ⊢
  rw [List.getLast?_concat, Option.some.injEq] at hg
  subst hg
  rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.dropLast_concat,
    List.rotate_append_length_eq]
  rfl

/-- **The reading of a face from the entries of its darts**: when the entry of each dart of `L`, with the dart before
it, is the list of legs of its items `its`, the reading of `L` is the list of legs of the items read backwards. -/
theorem reading_of_entries (ws : WordProgram) (nm : Naming) {L : List Dt} {its : List (List RItem)}
    (h : List.Forall₂ (fun (ww : Dt × Dt) (it : List RItem) => dc.entry ww.1 ww.2 =
      (readingLegs ws nm it).map Sum.inl) (L.zip (L.rotate (L.length - 1))) its) :
    dc.reading L = (readingLegs ws nm its.reverse.flatten).map Sum.inl := by
  unfold Deco.reading
  cases hg : L.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp hg] at h ⊢
    cases h
    simp [readingLegs]
  | some g =>
    rw [rotate_length_sub_one L g hg] at h
    have hm := forall₂_map_eq h
    dsimp only
    rw [Deco.chain_eq_entries, hm, readingLegs_flatten, List.map_flatten, List.map_reverse, List.map_reverse,
      List.map_map]
    rfl

/-- **A face listed from another dart reads the rotated reading.** -/
theorem reading_rotate (L : List Dt) (j : ℕ) : ∃ t, dc.reading (L.rotate j) = (dc.reading L).rotate t := by
  rcases Nat.eq_zero_or_pos L.length with h0 | hpos
  · rw [List.length_eq_zero_iff.mp h0]; exact ⟨0, by simp⟩
  have hk : j % L.length ≤ L.length := (Nat.mod_lt _ hpos).le
  have e : L.rotate j = L.drop (j % L.length) ++ L.take (j % L.length) := by
    rw [← List.rotate_mod, List.rotate_eq_drop_append_take hk]
  have e₁ : dc.reading L = dc.headBlock (L.take (j % L.length)) (L.drop (j % L.length)) ++
      dc.tailBlock (L.take (j % L.length)) (L.drop (j % L.length)) := by
    conv_lhs => rw [← List.take_append_drop (j % L.length) L]
    exact dc.reading_append _ _
  refine ⟨(dc.headBlock (L.take (j % L.length)) (L.drop (j % L.length))).length, ?_⟩
  rw [e, dc.reading_swap, e₁, List.rotate_append_length_eq]

/-- **The reading of a face listed from any dart, from the entries of its darts.** -/
theorem reading_rotate_of_entries (ws : WordProgram) (nm : Naming) {L : List Dt} {its : List (List RItem)}
    (h : List.Forall₂ (fun (ww : Dt × Dt) (it : List RItem) => dc.entry ww.1 ww.2 =
      (readingLegs ws nm it).map Sum.inl) (L.zip (L.rotate (L.length - 1))) its) (j : ℕ) :
    ∃ t, dc.reading (L.rotate j) = ((readingLegs ws nm its.reverse.flatten).map Sum.inl).rotate t := by
  obtain ⟨t, ht⟩ := reading_rotate dc L j
  exact ⟨t, by rw [ht, reading_of_entries dc ws nm h]⟩

end SymPlGH.Paper.Section14Record
