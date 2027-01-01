module

public import SymPlGH.Even.Direct.White.WhiteBigonChordWords

/-!
# The indices of the corners of the segment

See Theorem 14.10. The corners of the segment are numbered in the order of the merged
face: the corner of a dart of the run and the corners of its fringe leaves take consecutive indices, the blocks of
different darts apart (`chordIdx_apart`). The `k`-th corner writes the outer `Y` ribbon `chordFresh base k 2` and,
through its junction, the ribbon `chordFresh base k 3` (`SegConsec`, `chordTerms_consec`); so the `Y` ribbon read by the
strip of every corner of the segment is `w` or a new `Y` ribbon (`chordNewYs_yIn`), and the new `Y` ribbons are
distinct (`chordNewYs_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

section Indices

variable (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base : ℕ)

/-- The chord index of a member of the run is at least the start index. -/
theorem chordIdx_ge : ∀ (j : ℕ) (run : List ℕ) (o : ℕ), o ∈ run → j ≤ chordIdx fringe j run o
  | _, [], _, h => absurd h List.not_mem_nil
  | j, o' :: run, o, h => by
      by_cases e : o' = o
      · subst e
        exact le_of_eq (chordIdx_head fringe j o' run).symm
      · rw [chordIdx_tail fringe j o' o run e]
        have := chordIdx_ge (j + 1 + (fringe o').length) run o ((List.mem_cons.mp h).resolve_left (Ne.symm e))
        omega

/-- **Different corners of the segment have different indices**: the corner of a dart and the corners of its fringe
leaves take consecutive indices, and the blocks of different darts are apart. -/
theorem chordIdx_apart : ∀ (j : ℕ) (run : List ℕ), run.Nodup → ∀ o ∈ run, ∀ o' ∈ run, o ≠ o' →
    ∀ p ≤ (fringe o).length, ∀ p' ≤ (fringe o').length,
      chordIdx fringe j run o + p ≠ chordIdx fringe j run o' + p'
  | _, [], _, o, h, _, _, _, _, _, _, _ => absurd h List.not_mem_nil
  | j, o₀ :: run, nd, o, ho, o', ho', ne, p, hp, p', hp' => by
      have nd' := List.nodup_cons.mp nd
      by_cases e : o₀ = o
      · subst e
        have h' : o' ∈ run := (List.mem_cons.mp ho').resolve_left (Ne.symm ne)
        rw [chordIdx_head fringe j o₀ run,chordIdx_tail fringe j o₀ o' run ne]
        have := chordIdx_ge fringe (j + 1 + (fringe o₀).length) run o' h'
        omega
      · by_cases e' : o₀ = o'
        · subst e'
          have h : o ∈ run := (List.mem_cons.mp ho).resolve_left (Ne.symm e)
          rw [chordIdx_head fringe j o₀ run,chordIdx_tail fringe j o₀ o run e]
          have := chordIdx_ge fringe (j + 1 + (fringe o₀).length) run o h
          omega
        · have h : o ∈ run := (List.mem_cons.mp ho).resolve_left (Ne.symm e)
          have h' : o' ∈ run := (List.mem_cons.mp ho').resolve_left (Ne.symm e')
          rw [chordIdx_tail fringe j o₀ o run e,chordIdx_tail fringe j o₀ o' run e']
          exact chordIdx_apart _ run nd'.2 o h o' h' ne p hp p' hp'

/-- The corners of a segment from the `j`-th on write the new `Y` ribbons of their indices. -/
def SegConsec : ℕ → List SegTerm → Prop
  | _, [] => True
  | j, t :: ts => t.yo = chordFresh base j 2 ∧ t.y = chordFresh base j 3 ∧ SegConsec (j+1) ts

/-- Consecutive segments are additive over concatenation. -/
theorem segConsec_append : ∀ (j : ℕ) (l₁ l₂ : List SegTerm), SegConsec base j l₁ →
    SegConsec base (j + l₁.length) l₂ → SegConsec base j (l₁ ++ l₂)
  | j, [], l₂, _, h₂ => by simpa using h₂
  | j, t :: l₁, l₂, h₁, h₂ => by
      obtain ⟨a,b,h₁⟩ := h₁
      refine ⟨a,b,segConsec_append (j+1) l₁ l₂ h₁ ?_⟩
      have e : j + 1 + l₁.length = j + (t :: l₁).length := by simp only [List.length_cons]; omega
      rw [e]
      exact h₂

/-- There is one fringe term per fringe leaf. -/
theorem fringeTerms_length : ∀ (j : ℕ) (fs : List FringeLeaf), (fringeTerms base j fs).length = fs.length
  | _, [] => rfl
  | j, _ :: fs => by simp [fringeTerms,fringeTerms_length (j+1) fs]

/-- The fringe terms are consecutive. -/
theorem fringeTerms_consec : ∀ (j : ℕ) (fs : List FringeLeaf), SegConsec base j (fringeTerms base j fs)
  | _, [] => trivial
  | j, f :: fs => by
      show SegConsec base j (fringeTerm base j f :: fringeTerms base (j+1) fs)
      exact ⟨rfl,rfl,fringeTerms_consec (j+1) fs⟩

/-- **The corners of the segment write the new `Y` ribbons of their indices.** -/
theorem chordTerms_consec : ∀ (j : ℕ) (run : List ℕ), SegConsec base j (chordTerms M fringe base j run)
  | _, [] => trivial
  | j, o :: run => by
      show SegConsec base j (liveTerm M base j o ::
        (fringeTerms base (j+1) (fringe o) ++ chordTerms M fringe base (j + 1 + (fringe o).length) run))
      refine ⟨rfl,rfl,segConsec_append base (j+1) _ _ (fringeTerms_consec base (j+1) (fringe o)) ?_⟩
      rw [fringeTerms_length]
      exact chordTerms_consec (j + 1 + (fringe o).length) run

/-- The fresh names of slot two of consecutive terms appear in the terms. -/
theorem segConsec_yo_mem : ∀ (j : ℕ) (ts : List SegTerm), SegConsec base j ts → ∀ k < ts.length,
    chordFresh base (j + k) 2 ∈ ts.map SegTerm.yo
  | _, [], _, k, hk => absurd hk (by simp)
  | j, t :: ts, h, k, hk => by
      obtain ⟨a,-,h⟩ := h
      cases k with
      | zero => simp [a]
      | succ k =>
          have := segConsec_yo_mem (j+1) ts h k (by simp at hk; omega)
          rw [show j + (k+1) = j + 1 + k by omega]
          exact List.mem_cons_of_mem _ this

/-- The fresh names of slot three of consecutive terms appear in the terms but the last. -/
theorem segConsec_y_mem : ∀ (j : ℕ) (ts : List SegTerm), SegConsec base j ts → ∀ k, k + 1 < ts.length →
    chordFresh base (j + k) 3 ∈ ts.dropLast.map SegTerm.y
  | _, [], _, k, hk => absurd hk (by simp)
  | j, t :: ts, h, k, hk => by
      obtain ⟨-,b,h⟩ := h
      have ne : ts ≠ [] := by
        rintro rfl
        simp only [List.length_cons,List.length_nil] at hk
        omega
      rw [List.dropLast_cons_of_ne_nil ne,List.map_cons]
      cases k with
      | zero => simp [b]
      | succ k =>
          have := segConsec_y_mem (j+1) ts h k (by simp at hk; omega)
          rw [show j + (k+1) = j + 1 + k by omega]
          exact List.mem_cons_of_mem _ this

/-- Every consecutive term has its slot two name at an index of the terms. -/
theorem segConsec_idx : ∀ (j : ℕ) (ts : List SegTerm), SegConsec base j ts → ∀ t ∈ ts,
    ∃ k < ts.length, t.yo = chordFresh base (j + k) 2
  | _, [], _, t, ht => absurd ht List.not_mem_nil
  | j, t₀ :: ts, h, t, ht => by
      obtain ⟨a,-,h⟩ := h
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨0,by simp,by rw [a,Nat.add_zero]⟩
      · obtain ⟨k,hk,e⟩ := segConsec_idx (j+1) ts h t ht
        exact ⟨k+1,by simp; omega,by rw [e,show j + 1 + k = j + (k+1) by omega]⟩

end Indices

section Segment

variable (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base : ℕ) (d : ℕ)

/-- Every corner of the segment has an index below its length; so do the corners of the fringe leaves of its darts. -/
theorem chordIdx_lt (Dnd : (M.chordDarts d).Nodup) : ∀ o ∈ M.chordDarts d,
    chordIdx fringe 0 (M.chordDarts d) o < (chordSeg M fringe base d).length ∧
    ∀ k < (fringe o).length, chordIdx fringe 0 (M.chordDarts d) o + 1 + k < (chordSeg M fringe base d).length := by
  intro o ho
  have cons := chordTerms_consec M fringe base 0 (M.chordDarts d)
  obtain ⟨tL,tF⟩ := chordTerms_mem_of M fringe base 0 (M.chordDarts d) Dnd o ho
  refine ⟨?_,fun k hk => ?_⟩
  · obtain ⟨k,hk,e⟩ := segConsec_idx base 0 _ cons _ tL
    simp only [liveTerm,Nat.zero_add] at e
    have := (chordFresh_inj (by omega) (by omega) e).1
    unfold chordSeg
    omega
  · have hf : (fringe o)[k]? = some ((fringe o)[k]'hk) := List.getElem?_eq_getElem hk
    obtain ⟨k',hk',e⟩ := segConsec_idx base 0 _ cons _ (tF k _ hf)
    simp only [fringeTerm,Nat.zero_add] at e
    have := (chordFresh_inj (by omega) (by omega) e).1
    unfold chordSeg
    omega

/-- The `Y` ribbon read by the new strip of the `j`-th corner of the segment is `w` for the first corner, a new `Y`
ribbon written by the junction of the corner before it otherwise. -/
theorem chordNewYs_yIn (w j : ℕ) (hj : j < (chordSeg M fringe base d).length) :
    chordYIn base w j = w ∨ (0 < j ∧ chordYIn base w j ∈ chordNewYs M fringe base d) := by
  unfold chordYIn
  by_cases j0 : j = 0
  · exact Or.inl (by simp [j0])
  · refine Or.inr ⟨by omega,?_⟩
    simp only [j0,↓reduceIte]
    have := segConsec_y_mem base 0 _ (chordTerms_consec M fringe base 0 (M.chordDarts d)) (j - 1) (by
      unfold chordSeg at hj; omega)
    rw [Nat.zero_add] at this
    exact List.mem_append_right _ this

/-- The outer `Y` ribbon of the new strip of the `j`-th corner is a new `Y` ribbon. -/
theorem chordNewYs_yo (j : ℕ) (hj : j < (chordSeg M fringe base d).length) :
    chordFresh base j 2 ∈ chordNewYs M fringe base d := by
  have := segConsec_yo_mem base 0 _ (chordTerms_consec M fringe base 0 (M.chordDarts d)) j hj
  rw [Nat.zero_add] at this
  exact List.mem_append_left _ this

/-- The new `Y` ribbons are new names of the second and third kinds. -/
theorem chordNewYs_kind : ∀ y ∈ chordNewYs M fringe base d, ∃ k, y = chordFresh base k 2 ∨ y = chordFresh base k 3 := by
  intro y hy
  unfold chordNewYs at hy
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    rcases chordTerms_mem M fringe base 0 _ t ht with ⟨_,-,k,-,rfl⟩ | ⟨_,-,_,-,k,-,rfl⟩
    · exact ⟨k,Or.inl rfl⟩
    · exact ⟨k,Or.inl rfl⟩
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    rcases chordTerms_mem M fringe base 0 _ t (List.mem_of_mem_dropLast ht) with ⟨_,-,k,-,rfl⟩ | ⟨_,-,_,-,k,-,rfl⟩
    · exact ⟨k,Or.inr rfl⟩
    · exact ⟨k,Or.inr rfl⟩

/-- **The new `Y` ribbons are distinct**, when the names of the segment are. -/
theorem chordNewYs_nodup (nd : ((chordSeg M fringe base d).flatMap SegTerm.names).Nodup) :
    (chordNewYs M fringe base d).Nodup := by
  set ts := chordSeg M fringe base d with hts
  have sub : (ts.map SegTerm.yo ++ ts.map SegTerm.y).Subperm (ts.flatMap SegTerm.names) := by
    have p : (ts.map SegTerm.yo ++ ts.map SegTerm.y).Perm (ts.flatMap fun t => [t.yo,t.y]) :=
      (perm_flatMap_pair SegTerm.yo SegTerm.y ts).symm
    refine p.subperm.trans (subperm_flatMap _ _ ts fun t _ => ?_)
    exact (show [t.yo,t.y].Sublist [t.r,t.ℓ,t.x,t.yo,t.y,t.out] from
      .cons _ (.cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons _ .slnil)))))).subperm
  have nd₁ : (ts.map SegTerm.yo ++ ts.map SegTerm.y).Nodup := by
    obtain ⟨l,p,s⟩ := sub
    exact p.nodup_iff.mp (nd.sublist s)
  unfold chordNewYs
  rw [← hts]
  refine List.nodup_append.mpr ⟨(List.nodup_append.mp nd₁).1,
    ((List.nodup_append.mp nd₁).2.1).sublist ((List.dropLast_sublist ts).map _),fun a ha b hb e => ?_⟩
  exact (List.nodup_append.mp nd₁).2.2 a ha b (((List.dropLast_sublist ts).map _).subset hb) e

end Segment

end SymPlGH.Record.Direct
