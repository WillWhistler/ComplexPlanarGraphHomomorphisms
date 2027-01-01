module

public import SymPlGH.Even.Direct.White.WhiteBigonChordNext
public import SymPlGH.Even.Direct.White.WhiteBigonChordIdx

/-!
# The darts of the corners of the unfolded segment

See Theorem 14.10. The `j`-th corner of the segment of a run belongs to a dart of the
run: the corner of the dart itself, then the corners of its fringe leaves (`chordTermDarts`). The corner of a dart and
those of its fringe leaves take consecutive indices from the index of the dart (`chordTermDarts_getD`); the next dart
of the run starts right after the last fringe leaf of the dart before it (`chordIdx_next`), and the last corner of the
segment is that of the last dart or of its last fringe leaf (`chordIdx_last`). The grouping junction of the `i`-th
corner reads its outer ribbon `yo` and writes its ribbon `y`, the last one the ribbon after the segment
(`unfoldJunctions_ports`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- The dart of every corner of the segment of a run: each dart for its own corner and for those of its fringe
leaves. -/
def chordTermDarts (fringe : ℕ → List FringeLeaf) (D : List ℕ) : List ℕ :=
  D.flatMap fun o => o :: (fringe o).map fun _ => o

section Terms

variable (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base : ℕ)

/-- **The segment has one corner for every entry of the list of darts of its corners.** -/
theorem chordTermDarts_length : ∀ (j : ℕ) (D : List ℕ),
    (chordTermDarts fringe D).length = (chordTerms M fringe base j D).length
  | _, [] => rfl
  | j, o :: D => by
      have ih := chordTermDarts_length (j + 1 + (fringe o).length) D
      simp only [chordTermDarts, List.flatMap_cons, List.length_append, List.length_cons, List.length_map] at ih ⊢
      simp only [chordTerms, List.length_cons, List.length_append, fringeTerms_length base (j+1) (fringe o)]
      omega

/-- **The corner of a dart and those of its fringe leaves belong to the dart.** -/
theorem chordTermDarts_getD : ∀ (j : ℕ) (D : List ℕ), D.Nodup → ∀ o ∈ D, ∀ p ≤ (fringe o).length,
    (chordTermDarts fringe D).getD (chordIdx fringe j D o - j + p) 0 = o
  | _, [], _, _, h, _, _ => absurd h List.not_mem_nil
  | j, o' :: D, nd, o, h, p, hp => by
      by_cases e : o' = o
      · subst e
        rw [chordIdx_head fringe j o' D, Nat.sub_self, Nat.zero_add]
        simp only [chordTermDarts, List.flatMap_cons, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp; omega)]
        cases p with
        | zero => simp
        | succ p =>
            have hp' : p < (fringe o').length := by omega
            simp [hp']
      · have o'D : o ∈ D := (List.mem_cons.mp h).resolve_left (Ne.symm e)
        have ih := chordTermDarts_getD (j + 1 + (fringe o').length) D (List.nodup_cons.mp nd).2 o o'D p hp
        have ge := chordIdx_ge fringe (j + 1 + (fringe o').length) D o o'D
        rw [chordIdx_tail fringe j o' o D e]
        have idx : chordIdx fringe (j + 1 + (fringe o').length) D o - j + p =
            (1 + (fringe o').length) + (chordIdx fringe (j + 1 + (fringe o').length) D o -
              (j + 1 + (fringe o').length) + p) := by omega
        rw [idx]
        simp only [chordTermDarts, List.flatMap_cons, List.getD_eq_getElem?_getD] at ih ⊢
        rw [List.getElem?_append_right (by simp; omega)]
        have hl : 1 + (fringe o').length + (chordIdx fringe (j + 1 + (fringe o').length) D o -
            (j + 1 + (fringe o').length) + p) - (o' :: List.map (fun _ => o') (fringe o')).length =
            chordIdx fringe (j + 1 + (fringe o').length) D o - (j + 1 + (fringe o').length) + p := by
          simp only [List.length_cons, List.length_map]; omega
        rw [hl]
        exact ih

/-- **The next dart of a run starts right after the last fringe leaf of the dart before it.** -/
theorem chordIdx_next : ∀ (j : ℕ) (L : List ℕ), L.Nodup → ∀ i, i + 1 < L.length →
    chordIdx fringe j L (L.getD (i+1) 0) = chordIdx fringe j L (L.getD i 0) + 1 + (fringe (L.getD i 0)).length
  | _, [], _, i, hi => absurd hi (by simp)
  | j, o :: L, nd, 0, hi => by
      obtain ⟨o', L', rfl⟩ : ∃ o' L', L = o' :: L' := by
        cases L with
        | nil => simp at hi
        | cons o' L' => exact ⟨o', L', rfl⟩
      have ne : o ≠ o' := fun h => (List.nodup_cons.mp nd).1 (h ▸ List.mem_cons_self)
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [chordIdx_tail fringe j o o' _ ne, chordIdx_head, chordIdx_head]
  | j, o :: L, nd, i+1, hi => by
      have hi' : i + 1 < L.length := by simp at hi; omega
      have ih := chordIdx_next (j + 1 + (fringe o).length) L (List.nodup_cons.mp nd).2 i hi'
      have mem : ∀ k < L.length, o ≠ L.getD k 0 := fun k hk h =>
        (List.nodup_cons.mp nd).1 (by rw [h, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)
      simp only [List.getD_cons_succ]
      rw [chordIdx_tail fringe j o _ L (mem (i+1) hi'), chordIdx_tail fringe j o _ L (mem i (by omega))]
      exact ih

/-- **The last corner of the segment of a run** is that of its last dart or of the last fringe leaf of it. -/
theorem chordIdx_last : ∀ (j : ℕ) (L : List ℕ), L.Nodup → L ≠ [] →
    chordIdx fringe j L (L.getD (L.length - 1) 0) + 1 + (fringe (L.getD (L.length - 1) 0)).length =
      j + (chordTerms M fringe base j L).length
  | _, [], _, h => absurd rfl h
  | j, [o], _, _ => by
      simp [chordIdx_head, chordTerms, fringeTerms_length]
      omega
  | j, o :: o' :: L, nd, _ => by
      have ih := chordIdx_last (j + 1 + (fringe o).length) (o' :: L) (List.nodup_cons.mp nd).2 (by simp)
      have ne : o ≠ (o' :: L).getD ((o' :: L).length - 1) 0 := fun h =>
        (List.nodup_cons.mp nd).1 (by
          rw [h, List.getD_eq_getElem _ _ (by simp)]
          exact List.getElem_mem _)
      have e : (o :: o' :: L).getD ((o :: o' :: L).length - 1) 0 = (o' :: L).getD ((o' :: L).length - 1) 0 := by
        simp
      rw [e, chordIdx_tail fringe j o _ (o' :: L) ne, ih]
      simp only [chordTerms, List.length_cons, List.length_append, fringeTerms_length base (j+1) (fringe o)]
      omega

end Terms

/-- **The grouping junctions of an unfolded segment** (Theorem 14.10): the junction of the `i`-th corner reads its outer
ribbon `yo` and writes its ribbon `y`, or the ribbon `yOut` after the segment for the last corner. -/
theorem unfoldJunctions_ports (e₀ aW yOut : ℕ) : ∀ (ts : List SegTerm), ∀ v ∈ unfoldJunctions e₀ aW yOut ts,
    ∃ i t, ts[i]? = some t ∧ ∀ p ∈ v.2, p.1 = t.yo ∨ (i + 1 < ts.length ∧ p.1 = t.y) ∨
      (i + 1 = ts.length ∧ p.1 = yOut)
  | [], v, hv => absurd hv List.not_mem_nil
  | [t], v, hv => by
      simp only [unfoldJunctions, List.mem_singleton] at hv
      subst hv
      refine ⟨0, t, rfl, fun p hp => ?_⟩
      simp [bundleNode] at hp
      rcases hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  | t :: t' :: ts, v, hv => by
      simp only [unfoldJunctions, List.mem_cons] at hv
      rcases hv with rfl | hv
      · refine ⟨0, t, rfl, fun p hp => ?_⟩
        simp [bundleNode] at hp
        rcases hp with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨by simp, rfl⟩)
      · obtain ⟨i, t₀, hi, h⟩ := unfoldJunctions_ports e₀ aW yOut (t' :: ts) v (by simpa [unfoldJunctions] using hv)
        refine ⟨i + 1, t₀, by simpa using hi, fun p hp => ?_⟩
        rcases h p hp with h | ⟨lt, h⟩ | ⟨eq, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨by simp at lt ⊢; omega, h⟩)
        · exact Or.inr (Or.inr ⟨by simp at eq ⊢; omega, h⟩)

/-- The `i`-th corner of a segment from the `j`-th on writes the new ribbons of the index `j + i`. -/
theorem segConsec_getElem? (base : ℕ) : ∀ (j : ℕ) (ts : List SegTerm), SegConsec base j ts → ∀ i t, ts[i]? = some t →
    t.yo = chordFresh base (j + i) 2 ∧ t.y = chordFresh base (j + i) 3
  | _, [], _, i, t, h => by simp at h
  | j, t' :: ts, h, 0, t, ht => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
      subst ht
      exact ⟨by simpa using h.1, by simpa using h.2.1⟩
  | j, t' :: ts, h, i+1, t, ht => by
      have := segConsec_getElem? base (j+1) ts h.2.2 i t (by simpa using ht)
      rwa [show j + 1 + i = j + (i + 1) by omega] at this

end SymPlGH.Record.Direct
