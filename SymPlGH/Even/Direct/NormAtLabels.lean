module

public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.TD.TDOracleMerge

/-!
# The labels read by a split value

Lemmas 14.34, 14.36 and 14.37.

The decorated letters of a term are those of the words of its references in their orientations
(`expandM_mem_refOf`, `mem_expandM_of_mem_refs`); a word read in either orientation carries the same labels
(`decoWordAt_label_flip`). A value split at its letter midpoint by the kind of its key reads only the nodes of the
references of the value (`exists_ref_of_mem_refs_normAt`), so every letter it reads carries the label of a letter read
by the value (`exists_label_expandM_normAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} (P : DecoProgram)

/-- **A decorated letter of a term is a letter of the word of one of its references** in its orientation, under its
member. -/
theorem expandM_mem_refOf :
    ∀ (τ : DecoSel R G) {x : DecoLetter × G}, x ∈ expandM P τ →
      ∃ r ∈ τ.refs, x.1 ∈ decoWordAt P r.1 r.2.2 ∧ x.2 = r.2.1
  | .lit _, _, h => by simp [expandM] at h
  | .ref j g b, x, h => by
      simp only [expandM, List.mem_map] at h
      obtain ⟨u, hu, rfl⟩ := h
      exact ⟨(j, g, b), by simp [DecoSel.refs], hu, rfl⟩
  | .cat y z, x, h => by
      simp only [expandM, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨r, hr, h1, h2⟩ := expandM_mem_refOf y h
        exact ⟨r, by simp [DecoSel.refs, hr], h1, h2⟩
      · obtain ⟨r, hr, h1, h2⟩ := expandM_mem_refOf z h
        exact ⟨r, by simp [DecoSel.refs, hr], h1, h2⟩
  | .dupRef _ _ _ _, _, h => by simp [expandM] at h

/-- **Every letter of the word of a reference of a term is a decorated letter of the term** under the member of the
reference. -/
theorem mem_expandM_of_mem_refs :
    ∀ (σ : DecoSel R G) {r : ℕ × G × Bool}, r ∈ σ.refs → ∀ u ∈ decoWordAt P r.1 r.2.2, (u, r.2.1) ∈ expandM P σ
  | .lit _, _, h, _, _ => by simp [DecoSel.refs] at h
  | .ref j g b, r, h, u, hu => by
      simp only [DecoSel.refs, List.mem_singleton] at h
      subst h
      simp only [expandM, List.mem_map]
      exact ⟨u, hu, rfl⟩
  | .cat y z, r, h, u, hu => by
      simp only [DecoSel.refs, List.mem_append] at h
      simp only [expandM, List.mem_append]
      rcases h with h | h
      · exact Or.inl (mem_expandM_of_mem_refs y h u hu)
      · exact Or.inr (mem_expandM_of_mem_refs z h u hu)
  | .dupRef _ _ _ _, _, h, _, _ => by simp [DecoSel.refs] at h

/-- **A word read in either orientation carries the same labels**: the dual of a decorated letter keeps its label. -/
theorem decoWordAt_label_flip {j : ℕ} {b : Bool} {u : DecoLetter} (hu : u ∈ decoWordAt P j b) (b' : Bool) :
    ∃ u' ∈ decoWordAt P j b', u'.2.1 = u.2.1 := by
  have key : ∃ w ∈ P.word j, w.2.1 = u.2.1 := by
    cases b
    · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at hu
      obtain ⟨w, hw, rfl⟩ := hu
      exact ⟨w, hw, rfl⟩
    · simp only [decoWordAt, ↓reduceIte] at hu
      exact ⟨u, hu, rfl⟩
  obtain ⟨w, hw, hwl⟩ := key
  cases b'
  · refine ⟨DecoLetter.dual w, ?_, hwl⟩
    simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse]
    exact ⟨w, hw, rfl⟩
  · exact ⟨w, by simpa [decoWordAt] using hw, hwl⟩

/-- The references of a concatenation of terms are those of the terms. -/
theorem refs_catAll_append : ∀ xs ys : List (DecoSel R G),
    (DecoSel.catAll (xs ++ ys)).refs = (DecoSel.catAll xs).refs ++ (DecoSel.catAll ys).refs
  | [], ys => by simp [DecoSel.catAll, DecoSel.refs]
  | x :: xs, ys => by
      simp only [List.cons_append, DecoSel.catAll, DecoSel.refs, refs_catAll_append xs ys, List.append_assoc]

/-- The references of a concatenation of single references are those references. -/
theorem refs_catAll_map_ref {α : Type} (fi : α → ℕ) (fg : α → G) (fb : α → Bool) : ∀ ks : List α,
    (DecoSel.catAll (R := R) (ks.map fun k => DecoSel.ref (fi k) (fg k) (fb k))).refs =
      ks.map fun k => (fi k, fg k, fb k)
  | [] => rfl
  | k :: ks => by simp only [List.map_cons, DecoSel.catAll, DecoSel.refs, refs_catAll_map_ref fi fg fb ks,
      List.singleton_append]

/-- **A value split by the kind of its key reads only the nodes of the references of the value.** -/
theorem exists_ref_of_mem_refs_normAt (len : ℕ → ℕ) (k : ℕ) (σ : DecoSel R G) {r : ℕ × G × Bool}
    (hr : r ∈ (normAt len k σ).refs) : ∃ r' ∈ σ.refs, r'.1 = r.1 := by
  unfold normAt at hr
  split_ifs at hr
  · rw [cupNorm, cupSegs, refs_catAll_append, refs_catAll_map_ref, refs_catAll_map_ref] at hr
    simp only [List.mem_append, List.mem_map, List.mem_reverse] at hr
    rcases hr with ⟨kk, hk, rfl⟩ | ⟨kk, hk, rfl⟩ <;>
    · simp only [cupMidKeys, List.mem_map] at hk
      obtain ⟨r', hr', rfl⟩ := hk
      exact ⟨r', List.mem_of_mem_take hr', rfl⟩
  · rw [capNorm, capSegs, refs_catAll_append, refs_catAll_map_ref, refs_catAll_map_ref] at hr
    simp only [List.mem_append, List.mem_map, List.mem_reverse] at hr
    rcases hr with ⟨kk, hk, rfl⟩ | ⟨kk, hk, rfl⟩ <;>
    · simp only [capMidKeys, List.mem_map] at hk
      obtain ⟨r', hr', rfl⟩ := hk
      exact ⟨r', List.mem_of_mem_drop hr', rfl⟩
  · rw [refs_stripNorm] at hr
    exact ⟨r, hr, rfl⟩
  · exact ⟨r, hr, rfl⟩

/-- **Every letter read by a split value carries the label of a letter read by the value** (Section 12): the
split reads only nodes of the references of the value, in either orientation. -/
theorem exists_label_expandM_normAt (len : ℕ → ℕ) (k : ℕ) (σ : DecoSel R G) {x : DecoLetter × G}
    (hx : x ∈ expandM P (normAt len k σ)) : ∃ y ∈ expandM P σ, y.1.2.1 = x.1.2.1 := by
  obtain ⟨r, hr, hu, -⟩ := expandM_mem_refOf P _ hx
  obtain ⟨r', hr', hrr⟩ := exists_ref_of_mem_refs_normAt len k σ hr
  rw [← hrr] at hu
  obtain ⟨u', hu', hl⟩ := decoWordAt_label_flip P hu r'.2.2
  exact ⟨(u', r'.2.1), mem_expandM_of_mem_refs P σ hr' u' hu', hl⟩

end SymPlGH.Record.Direct
