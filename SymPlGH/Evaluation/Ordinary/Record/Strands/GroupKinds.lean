module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerScan
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreLawAbsorb

/-!
# The kinds of the compiled groups

See Lemma 17.27. The scan of a plane tree code emits guarded groups only with
roles whose configurations are read (`isGuardedRole`), and bare roles only for line exchanges
(`bringLine`), line swaps and collected blocks. So every group of the compiled expression has its
kind (`groupKind_compiledGroupsOf`), for every code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry

variable {N : ℕ} {W : Type}

namespace ScanState

/-- Bringing a line into focus keeps the group kinds. -/
theorem bringLine_groupKind (st : ScanState N W) (h : ∀ g ∈ st.groups, Ribbon.GroupKind g) :
    ∀ g ∈ st.bringLine.groups, Ribbon.GroupKind g := by
  unfold bringLine
  split
  · exact h
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact h g hg
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
      rfl

/-- Emitting groups of valid kinds keeps the group kinds. -/
theorem emit_groupKind (st : ScanState N W) (gs : List (Group N W)) (h : ∀ g ∈ st.groups, Ribbon.GroupKind g)
    (h' : ∀ g ∈ gs, Ribbon.GroupKind g) : ∀ g ∈ (st.emit gs).groups, Ribbon.GroupKind g := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact h g hg
  · exact h' g hg

end ScanState

variable (hN : 0 < N) (steps : List WalkStep)

/-- A centre event keeps the group kinds. -/
theorem centreEvent_groupKind (u i : ℕ) (closing : Bool) (st : ScanState N W)
    (h : ∀ g ∈ st.groups, Ribbon.GroupKind g) :
    ∀ g ∈ (centreEvent hN steps u i closing st).groups, Ribbon.GroupKind g := by
  have h1 : ∀ g ∈ (if EvenDue steps u i closing then
      { st.bringLine with groups := st.bringLine.groups ++
          [Group.guarded st.bringLine.focus (.evenField (residue hN (degreeAt steps u)))] }
      else st).groups, Ribbon.GroupKind g := by
    split_ifs
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact ScanState.bringLine_groupKind st h g hg
      · rw [List.mem_singleton] at hg
        subst hg
        simp [Ribbon.GroupKind, Ribbon.isGuardedRole]
    · exact h
  unfold centreEvent
  dsimp only
  generalize (if EvenDue steps u i closing then
      { st.bringLine with groups := st.bringLine.groups ++
          [Group.guarded st.bringLine.focus (.evenField (residue hN (degreeAt steps u)))] }
      else st) = st1 at h1 ⊢
  split_ifs
  · exact ScanState.emit_groupKind st1 _ h1 (by simp [Ribbon.GroupKind, Ribbon.isGuardedRole])
  · exact ScanState.emit_groupKind st1 _ h1 (by simp [Ribbon.GroupKind, Ribbon.isGuardedRole])
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact ScanState.bringLine_groupKind st1 h1 g hg
    · rw [List.mem_singleton] at hg
      subst hg
      simp [Ribbon.GroupKind, Ribbon.isGuardedRole]

/-- A scan step keeps the group kinds. -/
theorem scanStep_groupKind (st : ScanState N W) (k : ℕ) (h : ∀ g ∈ st.groups, Ribbon.GroupKind g) :
    ∀ g ∈ (scanStep hN steps st k).groups, Ribbon.GroupKind g := by
  unfold scanStep
  dsimp only
  by_cases h1 : tagAt steps k = 1
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact centreEvent_groupKind hN steps _ 0 true st h
    · exact h
  · simp only [h1, ↓reduceIte]
    have hst1 : ∀ g ∈ (if st.items.head? = some (Item.centre (vertexAt steps k)) then
        centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st).groups, Ribbon.GroupKind g := by
      split_ifs
      · exact centreEvent_groupKind hN steps _ _ false st h
      · exact h
    generalize (if st.items.head? = some (Item.centre (vertexAt steps k)) then
        centreEvent hN steps (vertexAt steps k) (legIndex steps k) false st else st) = st1 at hst1 ⊢
    by_cases h2 : tagAt steps k = 2
    · simp only [h2, ↓reduceIte]
      split_ifs
      · exact ScanState.emit_groupKind st1 _ hst1 (by simp [Ribbon.GroupKind, Ribbon.isGuardedRole])
      · exact hst1
    simp only [h2, ↓reduceIte]
    have he := ScanState.emit_groupKind st1 [Group.guarded st1.focus (.edge (outN steps k))] hst1
      (by simp [Ribbon.GroupKind, Ribbon.isGuardedRole])
    split_ifs
    · intro g hg
      rcases List.mem_append.mp hg with hg | hg
      · exact ScanState.bringLine_groupKind _ he g hg
      · rw [List.mem_singleton] at hg
        subst hg
        simp [Ribbon.GroupKind, Ribbon.isGuardedRole]
    · exact ScanState.emit_groupKind _ _ he (by simp [Ribbon.GroupKind, Ribbon.isGuardedRole])

/-- The cap groups have valid kinds. -/
theorem capGroups_groupKind : ∀ (done : List (ℕ × Bool)) (caps : List ℕ),
    ∀ g ∈ (capGroups done caps : List (Group N W)), Ribbon.GroupKind g
  | _, [] => by simp [capGroups]
  | done, e :: rest => by
    intro g hg
    simp only [capGroups, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp [Ribbon.GroupKind, Ribbon.isGuardedRole]
    · exact capGroups_groupKind _ rest g hg

/-- The compiled groups have valid kinds. -/
theorem groupKind_compiledGroups (words : W → List (LineLetter N)) (caps : List ℕ) (blocks : List W) :
    ∀ g ∈ compiledGroups hN steps words caps blocks, Ribbon.GroupKind g := by
  unfold compiledGroups
  dsimp only
  have hfold : ∀ (n : ℕ) (st : ScanState N W), (∀ g ∈ st.groups, Ribbon.GroupKind g) →
      ∀ g ∈ ((List.range n).foldl (scanStep hN steps) st).groups, Ribbon.GroupKind g := by
    intro n
    induction n with
    | zero => intro st h; simpa using h
    | succ n ih =>
      intro st h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact scanStep_groupKind hN steps _ n (ih st h)
  intro g hg
  simp only [List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg; exact rfl
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg; exact rfl
  · revert g hg
    split_ifs
    · exact centreEvent_groupKind hN steps 0 0 true _ (hfold _ _ (by simp))
    · exact hfold _ _ (by simp)
  · exact capGroups_groupKind _ _ g hg

/-- **Every group of the compiled expression of a plane tree code has its kind.** -/
theorem groupKind_compiledGroupsOf (words : W → List (LineLetter N))
    (collect : List (LineLetter N) → Option (List W)) (code : PlaneTreeCode) :
    ∀ g ∈ compiledGroupsOf hN words collect code, Ribbon.GroupKind g := by
  unfold compiledGroupsOf
  split_ifs
  · simp [Ribbon.GroupKind, Ribbon.isGuardedRole]
  · split
    · simp [Ribbon.GroupKind, Ribbon.isGuardedRole]
    · exact groupKind_compiledGroups hN _ words _ _

end SymPlGH.Evaluation.Ordinary.TypedRecord
