module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerScan

/-!
# The compiled groups are admissible

The scan of a plane tree code emits guarded groups only with roles other than the root (among them
the line exchanges of `bringLine`), and bare roles only for line swaps and collected blocks. So every
group of the compiled expression is admissible (`admissible_compiledGroupsOf`), for every code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {N : ℕ} {W : Type}

namespace ScanState

/-- Bringing a line into focus keeps the groups admissible. -/
theorem bringLine_admissible (st : ScanState N W) (h : ∀ g ∈ st.groups, g.Admissible) :
    ∀ g ∈ st.bringLine.groups, g.Admissible := by
  unfold bringLine
  split
  · exact h
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact h g hg
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
      simp [Group.Admissible]

/-- Emitting admissible groups keeps the groups admissible. -/
theorem emit_admissible (st : ScanState N W) (gs : List (Group N W)) (h : ∀ g ∈ st.groups, g.Admissible)
    (h' : ∀ g ∈ gs, g.Admissible) : ∀ g ∈ (st.emit gs).groups, g.Admissible := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact h g hg
  · exact h' g hg

end ScanState

variable (hN : 0 < N) (steps : List WalkStep)

/-- A centre event keeps the groups admissible. -/
theorem centreEvent_admissible (u i : ℕ) (closing : Bool) (st : ScanState N W)
    (h : ∀ g ∈ st.groups, g.Admissible) :
    ∀ g ∈ (centreEvent hN steps u i closing st).groups, g.Admissible := by
  have h1 : ∀ g ∈ (if EvenDue steps u i closing then
      { st.bringLine with groups := st.bringLine.groups ++
          [Group.guarded st.bringLine.focus (.evenField (residue hN (degreeAt steps u)))] }
      else st).groups, g.Admissible := by
    split_ifs
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact ScanState.bringLine_admissible st h g hg
      · rw [List.mem_singleton] at hg
        subst hg
        simp [Group.Admissible]
    · exact h
  unfold centreEvent
  dsimp only
  generalize (if EvenDue steps u i closing then
      { st.bringLine with groups := st.bringLine.groups ++
          [Group.guarded st.bringLine.focus (.evenField (residue hN (degreeAt steps u)))] }
      else st) = st1 at h1 ⊢
  split_ifs
  · exact ScanState.emit_admissible st1 _ h1 (by simp [Group.Admissible])
  · exact ScanState.emit_admissible st1 _ h1 (by simp [Group.Admissible])
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact ScanState.bringLine_admissible st1 h1 g hg
    · rw [List.mem_singleton] at hg
      subst hg
      simp [Group.Admissible]

/-- A scan step keeps the groups admissible. -/
theorem scanStep_admissible (st : ScanState N W) (k : ℕ) (h : ∀ g ∈ st.groups, g.Admissible) :
    ∀ g ∈ (scanStep hN steps st k).groups, g.Admissible := by
  unfold scanStep
  dsimp only
  by_cases h1 : tagAt steps k = 1
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact centreEvent_admissible hN steps _ 0 true st h
    · exact h
  · simp only [h1, ↓reduceIte]
    have hst1 : ∀ g ∈ (if st.items.head? = some (Item.centre (vertexAt steps k)) then
        centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st).groups, g.Admissible := by
      split_ifs
      · exact centreEvent_admissible hN steps _ _ false st h
      · exact h
    generalize (if st.items.head? = some (Item.centre (vertexAt steps k)) then
        centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st) = st1 at hst1 ⊢
    by_cases h2 : tagAt steps k = 2
    · simp only [h2, ↓reduceIte]
      split_ifs
      · exact ScanState.emit_admissible st1 _ hst1 (by simp [Group.Admissible])
      · exact hst1
    simp only [h2, ↓reduceIte]
    have he := ScanState.emit_admissible st1 [Group.guarded st1.focus (.edge (outN steps k))] hst1
      (by simp [Group.Admissible])
    split_ifs
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact ScanState.bringLine_admissible _ he g hg
      · rw [List.mem_singleton] at hg
        subst hg
        simp [Group.Admissible]
    · exact ScanState.emit_admissible _ _ he (by simp [Group.Admissible])

/-- The cap groups are admissible. -/
theorem capGroups_admissible : ∀ (done : List (ℕ × Bool)) (caps : List ℕ),
    ∀ g ∈ (capGroups done caps : List (Group N W)), g.Admissible
  | _, [] => by simp [capGroups]
  | done, e :: rest => by
    intro g hg
    simp only [capGroups, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp [Group.Admissible]
    · exact capGroups_admissible _ rest g hg

/-- The compiled groups are admissible. -/
theorem admissible_compiledGroups (words : W → List (LineLetter N)) (caps : List ℕ) (blocks : List W) :
    ∀ g ∈ compiledGroups hN steps words caps blocks, g.Admissible := by
  unfold compiledGroups
  dsimp only
  have hfold : ∀ (n : ℕ) (st : ScanState N W), (∀ g ∈ st.groups, g.Admissible) →
      ∀ g ∈ ((List.range n).foldl (scanStep hN steps) st).groups, g.Admissible := by
    intro n
    induction n with
    | zero => intro st h; simpa using h
    | succ n ih =>
      intro st h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact scanStep_admissible hN steps _ n (ih st h)
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg; exact Or.inr ⟨_, rfl⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg; exact Or.inl ⟨_, _, rfl⟩
  · revert g hg
    split_ifs
    · exact centreEvent_admissible hN steps 0 0 true _ (hfold _ _ (by simp))
    · exact hfold _ _ (by simp)
  · exact capGroups_admissible _ _ g hg

/-- **Every group of the compiled expression of a plane tree code is admissible.** -/
theorem admissible_compiledGroupsOf (words : W → List (LineLetter N))
    (collect : List (LineLetter N) → Option (List W)) (code : PlaneTreeCode) :
    ∀ g ∈ compiledGroupsOf hN words collect code, g.Admissible := by
  unfold compiledGroupsOf
  split_ifs
  · simp [Group.Admissible]
  · split
    · simp [Group.Admissible]
    · exact admissible_compiledGroups hN _ words _ _

end SymPlGH.Evaluation.Ordinary.TypedRecord
