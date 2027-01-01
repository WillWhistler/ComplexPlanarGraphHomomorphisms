module

public import SymPlGH.Paper.Section14RecordMoveM2FacesTreeAt

/-!
# The first and the last corner of a re-rooted vertex (Lemma 14.8)

The corners around a vertex alternate in colour. A contour of the corners of a vertex after a black root that starts
with a leg starts with the contents of the first corner (white), which are not empty; one that ends with a leg ends
with the contents of the last corner (`head_seg_of_contour`, `last_seg_of_contour`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open SymPlGH.Source

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **The corners around a vertex alternate in colour.** -/
theorem black_left (st : OState D) (x : D) : st.black (st.S.left x) = !st.black x := by
  unfold OState.black
  exact st.C.colour_at_next_vertex (st.S.left x)

theorem black_left_inv (st : OState D) (x : D) : st.black (st.S.left⁻¹ x) = !st.black x := by
  have := black_left st (st.S.left⁻¹ x)
  have e : st.S.left (st.S.left⁻¹ x) = x := by simp
  rw [e] at this
  rw [this, Bool.not_not]

/-- **A contour of corners that starts with a leg starts with the contents of its first, white, corner**, when the
corner after it is black. -/
theorem head_seg_of_contour (st : OState D) {h : D} {ds : List D} (hw : st.black h = false)
    (hnext : ∀ h₂ rest, ds = h₂ :: rest → st.black h₂ = true) {n : ℕ}
    (hI : (((h :: ds).map st.cornerItems).flatten).head? = some (Sum.inl n)) :
    (st.seg h).head? = some (Sum.inl n) := by
  simp only [List.map_cons, List.flatten_cons, OState.cornerItems, hw, Bool.false_eq_true, ↓reduceIte,
    List.head?_append] at hI
  cases hs : st.seg h with
  | cons x l => rw [hs] at hI; simpa using hI
  | nil =>
    rw [hs] at hI
    cases ds with
    | nil => simp at hI
    | cons h₂ rest =>
      have hb := hnext h₂ rest rfl
      simp [OState.cornerItems, hb] at hI

/-- **A contour of corners that ends with a leg ends with the contents of its last, white, corner**, when the
corner before it is black. -/
theorem last_seg_of_contour (st : OState D) {b : D} {ds : List D} (hw : st.black b = false)
    (hprev : ∀ pre g, ds = pre ++ [g] → st.black g = true) {n : ℕ}
    (hI : (((ds ++ [b]).map st.cornerItems).flatten).getLast? = some (Sum.inl n)) :
    (st.seg b).getLast? = some (Sum.inl n) := by
  simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, OState.cornerItems, hw, Bool.false_eq_true, ↓reduceIte,
    List.getLast?_append] at hI
  cases hs : (st.seg b).getLast? with
  | some x => rw [hs] at hI; simpa using hI
  | none =>
    rw [hs] at hI
    rcases List.eq_nil_or_concat ds with rfl | ⟨pre, g, rfl⟩
    · simp at hI
    · have hb := hprev pre g (by simp)
      simp [OState.cornerItems, hb] at hI

end SymPlGH.Paper.Section14Record
