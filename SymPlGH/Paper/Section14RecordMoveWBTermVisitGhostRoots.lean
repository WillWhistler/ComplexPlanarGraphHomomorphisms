module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitStateFacts
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCanonRootsValue

/-!
# The unshaded bigon on records: the ghost roots of the record and of the state (Theorem 14.10, `The diagram`)

A tree of a record that is an empty equality tensor under crossings matches only a state tree that cleans to a ghost
(`merged_ghost_of_isGhostR`), and a state tree without ghost children that cleans to a ghost is a ghost
(`CTree.isGhost_of_clean`). So, for a state whose roots are no ghosts other than the empty COPY vertex, the ghost roots
of a record describing it are the roots of the empty COPY vertices (`ghostRoot_iff_of_verts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## Trees -/

theorem isGhost_stackOn_rec : ∀ (ps : StripStack) (C : CTree), (stackOn ps C).isGhost = C.isGhost
  | [], _ => rfl
  | (_, _, _) :: ps, C => by simp only [stackOn, CTree.isGhost]; exact isGhost_stackOn_rec ps C

theorem visit_merged_copy_nil_right {t : CTree} (h : CTree.Merged t (.copy .nil)) : t = .copy .nil := by
  generalize hX : (CTree.copy .nil : CTree) = X at h
  cases h with
  | leaf => cases hX
  | decoder => cases hX
  | strip ps c C hps _ _ =>
    cases ps with
    | nil => exact absurd rfl hps
    | cons x ps => obtain ⟨W, a, b⟩ := x; simp [stackOn] at hX
  | copy cs CS hm =>
    cases hX
    rw [mergedF_nil_right hm]

/-- **A record tree that is an empty equality tensor under crossings matches only state trees that clean to a
ghost.** -/
theorem merged_ghost_of_isGhostR (ws : WordProgram) (nm : Naming) :
    ∀ (u : RTree) {X : CTree}, u.isGhostR = true → CTree.Merged (u.toCTree ws nm) X → X.isGhost = true
  | .equality .nil, X, _, h => by
    simp only [RTree.toCTree, RForest.toCForest] at h
    cases h with
    | copy cs CS hm => rw [mergedF_nil_left hm]; rfl
  | .equality (.cons _ _), _, hg, _ => by simp [RTree.isGhostR] at hg
  | .crossing key p inv c, X, hg, h => by
    simp only [RTree.isGhostR] at hg
    simp only [RTree.toCTree] at h
    generalize hT : CTree.strip (crossWord ws p inv) (names nm key nearSide 0 (crossWord ws p inv).length)
      (names nm key farSide 0 (crossWord ws p inv).length) (c.toCTree ws nm) = T at h
    cases h with
    | strip ps c' C _ _ hm =>
      simp only [CTree.strip.injEq] at hT
      obtain ⟨-, -, -, rfl⟩ := hT
      rw [isGhost_stackOn_rec]
      exact merged_ghost_of_isGhostR ws nm c hg hm
    | leaf => cases hT
    | decoder => cases hT
    | copy => cases hT
  | .readout _ _ _ _, _, hg, _ => by simp [RTree.isGhostR] at hg
  | .corner _, _, hg, _ => by simp [RTree.isGhostR] at hg

theorem readoutC_ne_copy (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ) (cs : CForest), readoutC nm key k Xs start len ≠ .copy cs
  | [], _, _, _ => by simp [readoutC]
  | _ :: _, _, _, _ => by simp [readoutC]

/-- **A record tree matching the empty COPY vertex is the empty equality tensor.** -/
theorem eq_nil_of_merged_copy_nil (ws : WordProgram) (nm : Naming) (u : RTree)
    (h : CTree.Merged (u.toCTree ws nm) (.copy .nil)) : u.isGhostR = true := by
  have h' := visit_merged_copy_nil_right h
  cases u with
  | equality cs =>
    cases cs with
    | nil => rfl
    | cons _ _ => simp [RTree.toCTree, RForest.toCForest] at h'
  | crossing _ _ _ _ => simp [RTree.toCTree] at h'
  | readout key k p dd => exact absurd h' (readoutC_ne_copy nm key k _ _ _ _)
  | corner _ => simp [RTree.toCTree] at h'

mutual
/-- **A tree without ghost children that cleans to a ghost is a ghost.** -/
theorem CTree.isGhost_of_clean : ∀ {t : CTree}, t.hasGhost = false → t.clean.isGhost = true → t.isGhost = true
  | .copy cs, hg, h => by
    simp only [CTree.clean] at h
    rw [CForest.eq_nil_of_clean_collapse hg h]; rfl
  | .strip W a b c, hg, h => by
    simp only [CTree.hasGhost] at hg
    simp only [CTree.clean] at h
    simp only [CTree.isGhost]
    split at h
    · exact CTree.isGhost_of_clean hg h
    · simp only [CTree.isGhost] at h
      exact CTree.isGhost_of_clean hg h
  | .decoder _ _, _, h => by simp [CTree.clean, CTree.isGhost] at h
  | .leaf _, _, h => by simp [CTree.clean, CTree.isGhost] at h

theorem CForest.eq_nil_of_clean_collapse : ∀ {cs : CForest}, cs.hasGhost = false → cs.clean.collapse.isGhost = true →
    cs = .nil
  | .nil, _, _ => rfl
  | .cons c rest, hg, h => by
    simp only [CForest.hasGhost, Bool.or_eq_false_iff] at hg
    obtain ⟨⟨hc₁, hc₂⟩, -⟩ := hg
    have hcg : c.clean.isGhost = false := by
      cases hcc : c.clean.isGhost
      · rfl
      · rw [CTree.isGhost_of_clean hc₂ hcc] at hc₁; exact absurd hc₁ (by decide)
    have hce : c.clean.isEmptyCopy = false := by
      cases hce : c.clean.isEmptyCopy
      · rfl
      · rw [(CTree.isEmptyCopy_iff _).mp hce] at hcg; exact absurd hcg (by decide)
    simp only [CForest.clean, hce, Bool.false_eq_true, ↓reduceIte] at h
    cases hr : rest.clean with
    | nil => rw [hr] at h; simp only [CForest.collapse] at h; rw [hcg] at h; exact absurd h (by decide)
    | cons _ _ => rw [hr] at h; simp [CForest.collapse, CTree.isGhost] at h
end

/-! ## The ghost roots -/

variable {Kt : OpenKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {e : Dt ≃ Fin r.graph.count} {t : OState Dt}

/-- **The ghost roots of a record describing a state are the roots of its empty COPY vertices**, when the state trees
have no ghost children and the roots are no ghosts other than the empty COPY vertex. -/
theorem ghostRoot_iff_of_verts
    (hV : ∃ vs : List (VRec Dt), vs.Perm t.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (t.C.shore v.root) v.tree (w.2.toCTree r.program nm)) vs r.vertexTrees)
    (hng : ∀ v ∈ t.verts, v.tree.hasGhost = false)
    (hroot : ∀ v ∈ t.verts, v.tree.isGhost = true → v.tree = .copy .nil) :
    ∀ x, WBVisitKeys.ghostRoot r (e x).val = true ↔ ∃ v ∈ t.verts, v.root = x ∧ v.tree = .copy .nil := by
  obtain ⟨vs, hvs, hF⟩ := hV
  intro x
  constructor
  · intro hg
    unfold WBVisitKeys.ghostRoot at hg
    obtain ⟨w, hw, hwx⟩ := List.any_eq_true.mp hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hwx
    obtain ⟨v, hv, hvw⟩ := forall₂_mem_right_m2d hF w hw
    have hv' := hvs.mem_iff.mp hv
    have hrx : v.root = x := e.injective (Fin.ext (hvw.1.trans hwx.1))
    have hcl := merged_ghost_of_isGhostR r.program nm w.2 hwx.2 hvw.2.2
    exact ⟨v, hv', hrx, hroot v hv' (CTree.isGhost_of_clean (hng v hv') hcl)⟩
  · rintro ⟨v, hv, hrx, hvt⟩
    obtain ⟨w, hw, hvw⟩ := forall₂_mem_left_exists hF (hvs.mem_iff.mpr hv)
    have hm := hvw.2.2
    rw [hvt] at hm
    have hgr := eq_nil_of_merged_copy_nil r.program nm w.2 hm
    unfold WBVisitKeys.ghostRoot
    refine List.any_eq_true.mpr ⟨w, hw, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨by rw [← hvw.1, hrx], hgr⟩

end SymPlGH.Paper.Section14Record
