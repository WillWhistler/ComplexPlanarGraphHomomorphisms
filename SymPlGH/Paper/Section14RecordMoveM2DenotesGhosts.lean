module

public import SymPlGH.Paper.Section14RecordMoveCleanTransfer
public import SymPlGH.Paper.Section14RecordMoveM2Lift
public import SymPlGH.Paper.Section14RecordDenotes

/-!
# Ghosts of the lifted trees and of the trees of a record (Lemma 14.23)

A renaming of the legs keeps ghosts (`CTree.isGhost_mapLegs`, `CTree.hasGhost_mapLegs`). Substituting at a leaf a tree
that is not a ghost and cleans like the leaf keeps a tree without ghost strips (`CTree.noGhostStrip_substAt`), so a
root tree with the marks put beside a corner leaf and made trivial has no ghost strip
(`noGhostStrip_liftStrip`). The only tree of a record standing for an empty equality tensor is the empty equality
tensor (`RTree.eq_nil_of_toCTree`), and a state tree without ghosts nor ghost strips that matches a record tree is an
empty equality tensor exactly when the record tree is (`matches_nil_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable (σ : ℕ → ℕ)

mutual
theorem CTree.isGhost_mapLegs : ∀ t : CTree, (t.mapLegs σ).isGhost = t.isGhost
  | .copy .nil => rfl
  | .copy (.cons _ _) => rfl
  | .strip _ _ _ c => CTree.isGhost_mapLegs c
  | .decoder _ _ => rfl
  | .leaf _ => rfl
end

mutual
theorem CTree.hasGhost_mapLegs : ∀ t : CTree, (t.mapLegs σ).hasGhost = t.hasGhost
  | .copy cs => CForest.hasGhost_mapLegs cs
  | .strip _ _ _ c => CTree.hasGhost_mapLegs c
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.hasGhost_mapLegs : ∀ cs : CForest, (cs.mapLegs σ).hasGhost = cs.hasGhost
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.mapLegs, CForest.hasGhost, CTree.isGhost_mapLegs σ t, CTree.hasGhost_mapLegs t,
      CForest.hasGhost_mapLegs rest]
end

/-! ## Substituting at a leaf -/

theorem CTree.isGhost_substAt (k : ℕ) {S : CTree} (hS : S.isGhost = false) :
    ∀ t : CTree, (t.substAt k S).isGhost = t.isGhost
  | .copy .nil => rfl
  | .copy (.cons _ _) => rfl
  | .strip _ _ _ c => CTree.isGhost_substAt k hS c
  | .decoder _ _ => rfl
  | .leaf j => by
    simp only [CTree.substAt]
    split
    · rw [hS]; rfl
    · rfl

theorem CTree.clean_substAt_leafLike (k : ℕ) {S : CTree} (hS : S.clean = (CTree.leaf k).clean) (t : CTree) :
    (t.substAt k S).clean = t.clean := by
  rw [CTree.clean_substAt_congr k hS t, CTree.substAt_leaf_self]

mutual
/-- **Substituting at a leaf a tree without ghost strips that is not a ghost and cleans like the leaf keeps a tree
without ghost strips.** -/
theorem CTree.noGhostStrip_substAt (k : ℕ) {S : CTree} (hg : S.isGhost = false) (hS : S.clean = (CTree.leaf k).clean)
    (hn : S.NoGhostStrip) : ∀ t : CTree, t.NoGhostStrip → (t.substAt k S).NoGhostStrip
  | .copy cs, h => CForest.noGhostStrip_substAt k hg hS hn cs h
  | .strip _ _ _ c, h => by
    refine ⟨?_, ?_, CTree.noGhostStrip_substAt k hg hS hn c h.2.2⟩
    · rw [CTree.isGhost_substAt k hg c]; exact h.1
    · rw [CTree.clean_substAt_leafLike k hS c]; exact h.2.1
  | .decoder _ _, _ => trivial
  | .leaf j, _ => by
    simp only [CTree.substAt]
    split
    · exact hn
    · trivial

theorem CForest.noGhostStrip_substAt (k : ℕ) {S : CTree} (hg : S.isGhost = false)
    (hS : S.clean = (CTree.leaf k).clean) (hn : S.NoGhostStrip) :
    ∀ cs : CForest, cs.NoGhostStripF → (cs.substAt k S).NoGhostStripF
  | .nil, _ => trivial
  | .cons t rest, h => ⟨CTree.noGhostStrip_substAt k hg hS hn t h.1, CForest.noGhostStrip_substAt k hg hS hn rest h.2⟩
end

theorem markTwo_ne_markOne_d : markTwo ≠ markOne := by decide

/-- **A root tree with the marks put at a corner and made trivial has no ghost strip**, when the old tree has none
and no mark leaf, and the corner leaf is not a mark. -/
theorem noGhostStrip_liftStrip {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (v : VRec D) (c : D)
    (h₁ : markOne ∉ v.tree.leaves) (h₂ : markTwo ∉ v.tree.leaves)
    (hk₁ : st.cname (st.S.left c) ≠ markOne) (hk₂ : st.cname (st.S.left c) ≠ markTwo) (hn : v.tree.NoGhostStrip) :
    (st.liftTree v c).stripMarks.NoGhostStrip := by
  unfold OState.liftTree CTree.stripMarks
  split_ifs
  · simp only [CTree.substAt, ite_true, markTwo_ne_markOne_d, ite_false,
      CTree.substAt_of_not_mem _ _ v.tree h₁, CTree.substAt_of_not_mem _ _ v.tree h₂]
    simp only [CForest.substAt, CTree.substAt, ite_true, markTwo_ne_markOne_d,
      show markOne ≠ markTwo from markTwo_ne_markOne_d.symm, ite_false, CTree.substAt_of_not_mem _ _ v.tree h₁,
      CTree.substAt_of_not_mem _ _ v.tree h₂]
    exact ⟨trivial, trivial, hn, trivial⟩
  · rw [CTree.substAt_substAt _ _ _ _ hk₁.symm v.tree h₁, CTree.substAt_substAt _ _ _ _ hk₂.symm v.tree h₂]
    refine CTree.noGhostStrip_substAt _ ?_ ?_ ?_ v.tree hn
    · simp [CTree.substAt, CForest.substAt, hk₁, hk₂, CTree.isGhost]
    · simp only [CTree.substAt, CForest.substAt, hk₁, hk₂, ite_false, ite_true, markTwo_ne_markOne_d,
        show markOne ≠ markTwo from markTwo_ne_markOne_d.symm]
      rfl
    · simp only [CTree.substAt, CForest.substAt, hk₁, hk₂, ite_false, ite_true, markTwo_ne_markOne_d,
        show markOne ≠ markTwo from markTwo_ne_markOne_d.symm]
      exact ⟨trivial, trivial, trivial, trivial⟩

end SymPlGH.Decision.Even.Open

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Empty equality tensors -/

theorem mergedF_nil_right_m2d {cs CS : CForest} (h : CForest.MergedF cs CS) : cs = .nil → CS = .nil :=
  CForest.MergedF.rec (motive_1 := fun _ _ _ => True) (motive_2 := fun cs CS _ => cs = .nil → CS = .nil)
    (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ => rfl) (fun _ _ _ _ _ _ _ _ e => by cases e)
    (fun _ inner _ hne _ ih e => by
      have := ih e
      cases inner with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [forestApp] at this) h

theorem mergedF_nil_left_m2d {cs CS : CForest} (h : CForest.MergedF cs CS) (e : CS = .nil) : cs = .nil := by
  cases h with
  | nil => rfl
  | cons => cases e
  | splice => cases e

/-- A record tree with the structure of an empty equality tensor is one. -/
theorem merged_copy_nil {x : CTree} (h : CTree.Merged x (.copy .nil)) : x = .copy .nil := by
  generalize hY : CTree.copy .nil = Y at h
  cases h with
  | leaf k => cases hY
  | decoder _ _ => cases hY
  | strip ps c C hne _ _ =>
    exfalso
    cases ps with
    | nil => exact hne rfl
    | cons p _ => obtain ⟨W, a, b⟩ := p; simp [stackOn] at hY
  | copy cs CS hF =>
    cases hY
    rw [mergedF_nil_left_m2d hF rfl]

/-- An empty equality tensor has the structure only of an empty equality tensor. -/
theorem merged_nil_copy {Y : CTree} (h : CTree.Merged (.copy .nil) Y) : Y = .copy .nil := by
  cases h with
  | copy cs CS hF => rw [mergedF_nil_right_m2d hF rfl]

/-- **The only tree of a record standing for an empty equality tensor is the empty equality tensor.** -/
theorem RTree.eq_nil_of_toCTree (ws : WordProgram) (nm : Naming) :
    ∀ {t : RTree}, t.toCTree ws nm = .copy .nil → t = .equality .nil
  | .equality .nil, _ => rfl
  | .equality (.cons _ _), h => by simp [RTree.toCTree, RForest.toCForest] at h
  | .crossing _ _ _ _, h => by simp [RTree.toCTree] at h
  | .readout _ _ _ _, h => by
    simp only [RTree.toCTree] at h
    revert h
    generalize (peel ws _ _).1 = Xs
    cases Xs <;> simp [readoutC]
  | .corner _, h => by simp [RTree.toCTree] at h

/-- **A state tree without ghosts nor ghost strips matching a record tree is an empty equality tensor exactly when the
record tree is.** -/
theorem matches_nil_iff {Kt : OpenKit} {s : Bool} {T : CTree} {t : RTree} {ws : WordProgram} {nm : Naming}
    (hM : CTree.Matches Kt s T (t.toCTree ws nm)) (hg : T.hasGhost = false) (hn : T.NoGhostStrip) :
    T = .copy .nil ↔ t = .equality .nil := by
  constructor
  · intro e
    subst e
    exact RTree.eq_nil_of_toCTree ws nm (merged_copy_nil hM.2)
  · intro e
    subst e
    have hc : T.clean = .copy .nil := merged_nil_copy hM.2
    by_cases hi : T.isGhost = true
    · exact CTree.eq_nil_of_isGhost hn hi
    · have := CTree.clean_ne_nil hg (by simpa using hi)
      rw [hc] at this; exact absurd this (by decide)

/-- **A list related elementwise to another, permuted, is related to the other permuted.** -/
theorem perm_forall₂ {α β : Type} {R : α → β → Prop} :
    ∀ {m l : List α}, m.Perm l → ∀ {l' : List β}, List.Forall₂ R l l' → ∃ m' : List β, m'.Perm l' ∧ List.Forall₂ R m m'
  | _, _, .nil, _, h => by cases h; exact ⟨[], List.Perm.nil, .nil⟩
  | _, _, .cons x p, _, h => by
    cases h with
    | cons hx hl =>
      obtain ⟨m', hm', hF⟩ := perm_forall₂ p hl
      exact ⟨_, hm'.cons _, .cons hx hF⟩
  | _, _, .swap x y l, _, h => by
    cases h with
    | cons hy h' =>
      cases h' with
      | cons hx hl => exact ⟨_, List.Perm.swap _ _ _, .cons hx (.cons hy hl)⟩
  | _, _, .trans p₁ p₂, _, h => by
    obtain ⟨n', hn', hF⟩ := perm_forall₂ p₂ h
    obtain ⟨m', hm', hF'⟩ := perm_forall₂ p₁ hF
    exact ⟨m', hm'.trans hn', hF'⟩

end SymPlGH.Paper.Section14Record
