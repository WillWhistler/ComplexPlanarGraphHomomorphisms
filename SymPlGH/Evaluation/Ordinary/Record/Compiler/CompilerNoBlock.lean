module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerScan

/-!
# The compiled groups after the blocks create no line

See Section 17. The collected blocks of the compiled expression are its first
groups; the line swaps, the scan of the walk and the caps use no block role (`noBlock_rest`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {N : ℕ} {W : Type}

/-- A list of groups without block roles. -/
def NoBlock (gs : List (Group N W)) : Prop := ∀ g ∈ gs, ∀ w, g.role ≠ .block w

/-- Group lists creating no block line are closed under concatenation. -/
theorem noBlock_append {gs gs' : List (Group N W)} (h : NoBlock gs) (h' : NoBlock gs') :
    NoBlock (gs ++ gs') := by
  intro g hg w
  rcases List.mem_append.mp hg with hg | hg
  · exact h g hg w
  · exact h' g hg w

/-- Bringing a line into focus creates no block. -/
theorem noBlock_bringLine (st : ScanState N W) (h : NoBlock st.groups) :
    NoBlock st.bringLine.groups := by
  unfold ScanState.bringLine
  split
  · exact h
  · refine noBlock_append h ?_
    intro g hg w
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
    simp [Group.role]

/-- Emitting groups without blocks creates no block. -/
theorem noBlock_emit (st : ScanState N W) (gs : List (Group N W)) (h : NoBlock st.groups)
    (h' : NoBlock gs) : NoBlock (st.emit gs).groups := noBlock_append h h'

/-- A single guarded group of a non-block role creates no block. -/
theorem noBlock_singleton (p : ℕ) (k : CompiledRole N W) (hk : ∀ w, k ≠ .block w) :
    NoBlock [Group.guarded p k] := by
  intro g hg w
  simp only [List.mem_singleton] at hg
  subst hg
  exact hk w

/-- A centre event creates no block line. -/
theorem noBlock_centreEvent (hN : 0 < N) (steps : List WalkStep) (u i : ℕ) (closing : Bool)
    (st : ScanState N W) (h : NoBlock st.groups) :
    NoBlock (centreEvent hN steps u i closing st).groups := by
  have tail : ∀ st1 : ScanState N W, NoBlock st1.groups →
      NoBlock (if closing then
          { st1.emit [Group.guarded st1.focus .counit] with items := st1.items.tail }
        else if 2 ≤ legCount steps u - i then
          { st1.emit [Group.guarded st1.focus .copy,
              Group.guarded st1.focus (.cup (outN steps (legPos steps u i)))] with
            items := Item.leg (outN steps (legPos steps u i)) ::
              Item.leg (!outN steps (legPos steps u i)) :: st1.items }
        else
          { st1.bringLine with
            items := Item.leg (outN steps (legPos steps u i)) :: st1.bringLine.items.tail
            groups := st1.bringLine.groups ++
              [Group.guarded st1.bringLine.focus
                (.oddField (residue hN (degreeAt steps u)) (outN steps (legPos steps u i)))] }).groups := by
    intro st1 h1
    split_ifs
    · exact noBlock_append h1 (noBlock_singleton _ _ (fun w => by simp))
    · exact noBlock_append h1 (by
        intro g hg w
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> simp [Group.role])
    · exact noBlock_append (noBlock_bringLine _ h1) (noBlock_singleton _ _ (fun w => by simp))
  unfold centreEvent
  dsimp only
  by_cases hd : EvenDue steps u i closing
  · simp only [hd, ↓reduceIte]
    exact tail _ (noBlock_append (noBlock_bringLine st h) (noBlock_singleton _ _ (fun w => by simp)))
  · simp only [hd, ↓reduceIte]
    exact tail st h

/-- A scan step creates no block. -/
theorem noBlock_scanStep (hN : 0 < N) (steps : List WalkStep) (st : ScanState N W) (k : ℕ)
    (h : NoBlock st.groups) : NoBlock (scanStep hN steps st k).groups := by
  unfold scanStep
  dsimp only
  by_cases ht : tagAt steps k = 1
  · simp only [ht, ↓reduceIte]
    split_ifs
    · exact noBlock_centreEvent hN steps _ _ _ st h
    · exact h
  · simp only [ht, ↓reduceIte]
    by_cases hh : st.items.head? = some (Item.centre (vertexAt steps k))
    · simp only [hh, ↓reduceIte]
      have H := noBlock_centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st h
      split_ifs
      all_goals first
        | exact noBlock_emit _ _ H (noBlock_singleton _ _ (by intro w; simp))
        | exact H
        | exact noBlock_append (noBlock_bringLine _ (noBlock_emit _ _ H
            (noBlock_singleton _ _ (by intro w; simp)))) (noBlock_singleton _ _ (by intro w; simp))
        | exact noBlock_emit _ _ (noBlock_emit _ _ H (noBlock_singleton _ _ (by intro w; simp)))
            (noBlock_singleton _ _ (by intro w; simp))
    · simp only [hh, ↓reduceIte]
      have H := h
      split_ifs
      all_goals first
        | exact noBlock_emit _ _ H (noBlock_singleton _ _ (by intro w; simp))
        | exact H
        | exact noBlock_append (noBlock_bringLine _ (noBlock_emit _ _ H
            (noBlock_singleton _ _ (by intro w; simp)))) (noBlock_singleton _ _ (by intro w; simp))
        | exact noBlock_emit _ _ (noBlock_emit _ _ H (noBlock_singleton _ _ (by intro w; simp)))
            (noBlock_singleton _ _ (by intro w; simp))

/-- The scan steps create no block line. -/
theorem noBlock_foldl (hN : 0 < N) (steps : List WalkStep) :
    ∀ (ks : List ℕ) (st : ScanState N W), NoBlock st.groups →
      NoBlock (ks.foldl (scanStep hN steps) st).groups
  | [], _, h => h
  | k :: ks, st, h => noBlock_foldl hN steps ks _ (noBlock_scanStep hN steps st k h)

/-- The cap groups create no block line. -/
theorem noBlock_capGroups : ∀ (done : List (ℕ × Bool)) (caps : List ℕ),
    NoBlock (capGroups (N := N) (W := W) done caps)
  | _, [] => by intro g hg; simp [capGroups] at hg
  | done, e :: rest => by
    unfold capGroups
    intro g hg w
    rcases List.mem_cons.mp hg with rfl | hg
    · simp [Group.role]
    · exact noBlock_capGroups _ rest g hg w

end SymPlGH.Evaluation.Ordinary.TypedRecord
