module

public import SymPlGH.Paper.Section14OpenUnmarkedWrapIf

/-!
# The cleaning of a state with one dead root (proof of Theorem 14.10)

When a state has no ghost and exactly one root strip over an empty COPY vertex, its cleaning after a move
(`OState.clean₃`) wraps that root and removes it as its only ghost (`clean₃_one_dead_root`): the root becomes an empty
COPY vertex, the white corners lose its legs, and every region map is capped at it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

theorem ghostVerts_of_free {v : VRec D} (hv : v.tree.hasGhost = true) :
    ∀ (pre post : List (VRec D)), (∀ u ∈ pre, u.tree.hasGhost = false) →
      ghostVerts (pre ++ v :: post) = pre ++ ⟨v.root, v.ds, v.tree.dropGhost⟩ :: post ∧
        ghostOf (pre ++ v :: post) = v.tree.theGhost
  | [], post, _ => by simp [ghostVerts, ghostOf, hv]
  | u :: pre, post, h => by
      have hu : u.tree.hasGhost = false := h u List.mem_cons_self
      obtain ⟨e₁, e₂⟩ := ghostVerts_of_free hv pre post fun w hw => h w (List.mem_cons_of_mem _ hw)
      simp only [List.cons_append, ghostVerts, ghostOf, hu, Bool.false_eq_true, ↓reduceIte, e₁, e₂, and_self]

/-- **The cleaning of a state with one dead root**: a state without ghosts with one root strip over an empty COPY
vertex and no other root that becomes a ghost strip is cleaned by wrapping that root and removing it. -/
theorem clean₃_one_dead_root (Kt : OpenKit) {T : OState D} (hng : NoGhost T) {pre post : List (VRec D)}
    {v : VRec D} (hv : T.verts = pre ++ v :: post) {W : Word} {A B : List ℕ}
    (hvt : v.tree = .strip W A B (.copy .nil)) (hother : ∀ u ∈ pre ++ post, u.tree.wrapGhost = u.tree) :
    T.clean₃ Kt = T.wrapRoot.dropGhost₁ Kt ∧
      (T.wrapRoot.dropGhost₁ Kt).verts = pre ++ ⟨v.root, v.ds, .copy .nil⟩ :: post ∧
      T.wrapRoot.ghostLegs = A ++ B ∧ T.wrapRoot.ghostY = WordNode.dualWord W := by
  have hT : T.dropGhosts Kt = T := Function.iterate_fixed (dropGhost_of_noGhost Kt hng) _
  set g : CTree := .strip W A B (.copy .nil) with hg
  have hwv : T.wrapRoot.verts = pre ++ ⟨v.root, v.ds, .copy (.cons g .nil)⟩ :: post := by
    show T.verts.map _ = _
    rw [hv, List.map_append, List.map_cons]
    have e₁ : ∀ l : List (VRec D), (∀ u ∈ l, u.tree.wrapGhost = u.tree) →
        l.map (fun u => (⟨u.root, u.ds, u.tree.wrapGhost⟩ : VRec D)) = l := fun l hl => by
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun u hu => by rw [hl u hu]; rfl
    rw [e₁ pre fun u hu => hother u (List.mem_append_left _ hu),
      e₁ post fun u hu => hother u (List.mem_append_right _ hu), hvt]
    simp [CTree.wrapGhost, CTree.isGhost, hg]
  have hpre : ∀ u ∈ pre, u.tree.hasGhost = false := fun u hu =>
    hng.1 u (by rw [hv]; exact List.mem_append_left _ hu)
  have hgw : (CTree.copy (.cons g .nil)).hasGhost = true := by
    simp [CTree.hasGhost, CForest.hasGhost, hg, CTree.isGhost]
  obtain ⟨e₁, e₂⟩ := ghostVerts_of_free (v := ⟨v.root, v.ds, .copy (.cons g .nil)⟩) hgw pre post hpre
  have hdg : (CTree.copy (.cons g .nil)).dropGhost = .copy .nil := by
    simp [CTree.dropGhost, CForest.dropGhost, hg, CTree.isGhost]
  have htg : (CTree.copy (.cons g .nil)).theGhost = g := by
    simp [CTree.theGhost, CForest.theGhost, hg, CTree.isGhost]
  have hverts : (T.wrapRoot.dropGhost₁ Kt).verts = pre ++ ⟨v.root, v.ds, .copy .nil⟩ :: post := by
    show ghostVerts T.wrapRoot.verts = _
    rw [hwv, e₁]
    simp only [hdg]
  have hgo : ghostOf T.wrapRoot.verts = g := by rw [hwv, e₂]; exact htg
  refine ⟨?_, hverts, ?_, ?_⟩
  · -- one removal, then no ghost is left
    unfold OState.clean₃
    rw [hT]
    have hng' : NoGhost (T.wrapRoot.dropGhost₁ Kt) := by
      refine ⟨fun u hu => ?_, fun e he => ?_⟩
      · rw [hverts] at hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hpre u hu
        · rcases List.mem_cons.mp hu with rfl | hu
          · rfl
          · exact hng.1 u (by rw [hv]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hu))
      · exact hng.2 e he
    have hany : T.wrapRoot.verts.any (fun v => v.tree.hasGhost) = true := by
      rw [hwv]; simp [hgw]
    have hstep : T.wrapRoot.dropGhost Kt = T.wrapRoot.dropGhost₁ Kt := by
      unfold OState.dropGhost; rw [if_pos hany]
    have hsize : 0 < ghostSize T.wrapRoot := by
      have hpos := CTree.size_pos (CTree.copy (.cons g .nil))
      have hm : (⟨v.root, v.ds, .copy (.cons g .nil)⟩ : VRec D) ∈ T.wrapRoot.verts := by rw [hwv]; simp
      have : (CTree.copy (.cons g .nil)).size ≤ vertsSize T.wrapRoot.verts :=
        List.le_sum_of_mem (List.mem_map_of_mem (f := fun v : VRec D => v.tree.size) hm)
      unfold ghostSize; omega
    unfold OState.dropGhosts
    obtain ⟨n, hn⟩ : ∃ n, ghostSize T.wrapRoot = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hsize).symm⟩
    rw [hn, Function.iterate_succ_apply, hstep]
    exact Function.iterate_fixed (dropGhost_of_noGhost Kt hng') _
  · unfold OState.ghostLegs; rw [hgo]; simp [hg, CTree.legs, CForest.legs]
  · unfold OState.ghostY; rw [hgo]; simp [hg, CTree.ghostWord]

/-- The records with the dead root wrapped. -/
theorem wrapRoot_verts_one_dead {T : OState D} {pre post : List (VRec D)}
    {v : VRec D} (hv : T.verts = pre ++ v :: post) {W : Word} {A B : List ℕ}
    (hvt : v.tree = .strip W A B (.copy .nil)) (hother : ∀ u ∈ pre ++ post, u.tree.wrapGhost = u.tree) :
    T.wrapRoot.verts = pre ++ ⟨v.root, v.ds, .copy (.cons (.strip W A B (.copy .nil)) .nil)⟩ :: post := by
  show T.verts.map _ = _
  rw [hv, List.map_append, List.map_cons]
  have e₁ : ∀ l : List (VRec D), (∀ u ∈ l, u.tree.wrapGhost = u.tree) →
      l.map (fun u => (⟨u.root, u.ds, u.tree.wrapGhost⟩ : VRec D)) = l := fun l hl => by
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun u hu => by rw [hl u hu]; rfl
  rw [e₁ pre fun u hu => hother u (List.mem_append_left _ hu),
    e₁ post fun u hu => hother u (List.mem_append_right _ hu), hvt]
  simp [CTree.wrapGhost, CTree.isGhost]

end SymPlGH.Decision.Even.Open
