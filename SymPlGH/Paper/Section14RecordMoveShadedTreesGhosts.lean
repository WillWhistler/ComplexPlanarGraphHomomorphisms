module

public import SymPlGH.Paper.Section14RecordMoveShadedTreesClean
public import SymPlGH.Paper.Section14OpenUnmarkedGhosts
public import SymPlGH.Paper.Section14RecordMoveM2Bridge

/-!
# Ghosts and dead strips (Lemma 14.9, proof of Lemma 14.23)

After a move the state removes its ghosts (`OState.dropGhosts`): chains of strips over an empty equality tensor, which
are the strips on legs that end nowhere. A ghost has no leaf and no decoder (`CTree.live_of_isGhost`); removing it
keeps the tree live or not (`CTree.live_dropGhost`) and keeps the cleaned tree without dead strips
(`CTree.clean_clearDead_dropGhost`); a live tree without ghosts has no dead strip (`CTree.clearDead_of_noGhost`).
So every vertex record of the state without its ghosts has the root and the darts of the record before, and, when
that tree is live, its cleaned tree is the cleaned tree before with its dead strips removed (`verts_dropGhosts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem CTree.live_of_isGhost : ∀ {t : CTree}, t.isGhost = true → CTree.live t = false
  | .copy .nil, _ => rfl
  | .copy (.cons _ _), h => by simp [CTree.isGhost] at h
  | .strip _ _ _ c, h => CTree.live_of_isGhost (t := c) h
  | .decoder _ _, h => by simp [CTree.isGhost] at h
  | .leaf _, h => by simp [CTree.isGhost] at h

theorem CTree.clean_clearDead_ghost {t : CTree} (h : t.isGhost = true) :
    (CTree.clearDead t).clean = .copy .nil :=
  CTree.clean_clearDead_dead t (CTree.live_of_isGhost h)

mutual
/-- **Removing the first ghost keeps a tree live or not.** -/
theorem CTree.live_dropGhost : ∀ t : CTree, CTree.live t.dropGhost = CTree.live t
  | .copy cs => CForest.live_dropGhost cs
  | .strip _ _ _ c => CTree.live_dropGhost c
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.live_dropGhost : ∀ cs : CForest, CForest.live cs.dropGhost = CForest.live cs
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.dropGhost]
    split_ifs with h₁ h₂
    · simp [CForest.live, CTree.live_of_isGhost h₁]
    · simp [CForest.live, CTree.live_dropGhost t]
    · simp [CForest.live, CForest.live_dropGhost rest]
end

mutual
/-- **Removing the first ghost keeps the cleaned tree without dead strips.** -/
theorem CTree.clean_clearDead_dropGhost : ∀ t : CTree,
    (CTree.clearDead t.dropGhost).clean = (CTree.clearDead t).clean
  | .copy cs => by
    simp only [CTree.dropGhost, CTree.clearDead, CTree.clean_copy, CForest.clean_clearDead_dropGhost cs]
  | .strip W a b c => by
    simp only [CTree.dropGhost, CTree.clearDead, CTree.live_dropGhost]
    split_ifs
    · exact CTree.clean_strip_congr _ _ _ (CTree.clean_clearDead_dropGhost c)
    · rfl
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.clean_clearDead_dropGhost : ∀ cs : CForest,
    (CForest.clearDead cs.dropGhost).clean = (CForest.clearDead cs).clean
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.dropGhost]
    split_ifs with h₁ h₂
    · simp only [CForest.clearDead, CForest.clean, CTree.clean_clearDead_ghost h₁, CTree.isEmptyCopy, ite_true]
    · simp only [CForest.clearDead, CForest.clean, CTree.clean_clearDead_dropGhost t]
    · simp only [CForest.clearDead, CForest.clean, CForest.clean_clearDead_dropGhost rest]
end

mutual
/-- A tree that is no ghost and has no ghost child is live. -/
theorem CTree.live_of_noGhost : ∀ t : CTree, t.hasGhost = false → t.isGhost = false → CTree.live t = true
  | .copy .nil, _, h => by simp [CTree.isGhost] at h
  | .copy (.cons u rest), h, _ => by
    have h' : (CForest.cons u rest).hasGhost = false := h
    simp only [CForest.hasGhost, Bool.or_eq_false_iff] at h'
    simp [CTree.live, CForest.live, CTree.live_of_noGhost u h'.1.2 h'.1.1]
  | .strip _ _ _ c, h, hg => CTree.live_of_noGhost c h hg
  | .decoder _ _, _, _ => rfl
  | .leaf _, _, _ => rfl

/-- **A live tree without ghosts has no dead strip.** -/
theorem CTree.clearDead_of_noGhost : ∀ t : CTree, t.hasGhost = false → CTree.live t = true → CTree.clearDead t = t
  | .copy cs, h, _ => by
    simp only [CTree.clearDead, CForest.clearDead_of_noGhost cs h]
  | .strip W a b c, h, hl => by
    have hc : CTree.live c = true := hl
    simp only [CTree.clearDead, hc, if_true, CTree.clearDead_of_noGhost c h hc]
  | .decoder _ _, _, _ => rfl
  | .leaf _, _, _ => rfl

theorem CForest.clearDead_of_noGhost : ∀ cs : CForest, cs.hasGhost = false → CForest.clearDead cs = cs
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [CForest.hasGhost, Bool.or_eq_false_iff] at h
    simp only [CForest.clearDead, CTree.clearDead_of_noGhost t h.1.2 (CTree.live_of_noGhost t h.1.2 h.1.1),
      CForest.clearDead_of_noGhost rest h.2]
end

/-! ## The records of the state without ghosts -/

section State

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **A record and its record after removing ghosts**: the same root and darts, the same liveness, and the same
cleaned tree without dead strips. -/
def GhostRel (v w : VRec D) : Prop :=
  v.root = w.root ∧ v.ds = w.ds ∧ CTree.live w.tree = CTree.live v.tree ∧
    (CTree.clearDead w.tree).clean = (CTree.clearDead v.tree).clean

theorem GhostRel.refl (v : VRec D) : GhostRel v v := ⟨rfl, rfl, rfl, rfl⟩

theorem GhostRel.trans {u v w : VRec D} (h₁ : GhostRel u v) (h₂ : GhostRel v w) : GhostRel u w :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

theorem forall₂_ghostRel_refl : ∀ vs : List (VRec D), List.Forall₂ GhostRel vs vs
  | [] => .nil
  | v :: vs => .cons (GhostRel.refl v) (forall₂_ghostRel_refl vs)

theorem forall₂_ghostRel_trans : ∀ {us vs ws : List (VRec D)}, List.Forall₂ GhostRel us vs →
    List.Forall₂ GhostRel vs ws → List.Forall₂ GhostRel us ws
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h hr, .cons h' hr' => .cons (h.trans h') (forall₂_ghostRel_trans hr hr')

theorem forall₂_ghostVerts : ∀ vs : List (VRec D), List.Forall₂ GhostRel vs (ghostVerts vs)
  | [] => .nil
  | v :: vs => by
    simp only [ghostVerts]
    split_ifs
    · exact .cons ⟨rfl, rfl, CTree.live_dropGhost v.tree, CTree.clean_clearDead_dropGhost v.tree⟩
        (forall₂_ghostRel_refl vs)
    · exact .cons (GhostRel.refl v) (forall₂_ghostVerts vs)

theorem forall₂_dropGhost (Kt : OpenKit) (st : OState D) : List.Forall₂ GhostRel st.verts (st.dropGhost Kt).verts := by
  unfold OState.dropGhost
  split
  · exact forall₂_ghostVerts st.verts
  · cases st.ghostEdge with
    | none => exact forall₂_ghostRel_refl _
    | some e => exact forall₂_ghostRel_refl _

theorem forall₂_dropGhost_iterate (Kt : OpenKit) : ∀ (n : ℕ) (st : OState D),
    List.Forall₂ GhostRel st.verts ((OState.dropGhost Kt)^[n] st).verts
  | 0, st => forall₂_ghostRel_refl _
  | n + 1, st => by
    rw [Function.iterate_succ_apply]
    exact forall₂_ghostRel_trans (forall₂_dropGhost Kt st) (forall₂_dropGhost_iterate Kt n _)

theorem forall₂_noGhost_aux : ∀ {vs ws : List (VRec D)}, List.Forall₂ GhostRel vs ws →
    (∀ w ∈ ws, w.tree.hasGhost = false) →
    List.Forall₂ (fun v w : VRec D => v.root = w.root ∧ v.ds = w.ds ∧
      (CTree.live v.tree = true → w.tree.clean = (CTree.clearDead v.tree).clean)) vs ws
  | [], [], .nil, _ => .nil
  | v :: _, w :: _, .cons hvw hr, hn => by
    refine .cons ⟨hvw.1, hvw.2.1, fun hl => ?_⟩ (forall₂_noGhost_aux hr fun u hu => hn u (List.mem_cons_of_mem _ hu))
    have hw := hn w List.mem_cons_self
    rw [← hvw.2.2.2, CTree.clearDead_of_noGhost w.tree hw (by rw [hvw.2.2.1]; exact hl)]

/-- **The records of the state without ghosts**: each has the root and the darts of the record before, and when that
tree is live, its cleaned tree is the cleaned tree before with its dead strips removed. -/
theorem verts_dropGhosts (Kt : OpenKit) (st : OState D) :
    List.Forall₂ (fun v w : VRec D => v.root = w.root ∧ v.ds = w.ds ∧
      (CTree.live v.tree = true → w.tree.clean = (CTree.clearDead v.tree).clean)) st.verts (st.dropGhosts Kt).verts :=
  forall₂_noGhost_aux (forall₂_dropGhost_iterate Kt (ghostSize st) st) (dropGhosts_noGhost Kt st).1

end State

end SymPlGH.Paper.Section14Record
