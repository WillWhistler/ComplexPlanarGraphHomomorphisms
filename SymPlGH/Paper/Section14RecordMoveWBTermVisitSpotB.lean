module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSpotA

/-!
# The unshaded bigon on records: the place of the visit, trees and names (Theorem 14.10, `The diagram`)

In the context of the visit the crossing `κQ` is a crossing by the passage (`VisitCtx.kQ_inv`), the names of the
corner leaves of the vertex trees are distinct (`VisitCtx.names_nodup`), the visited corners other than roots have
distinct names (`VisitCtx.names_inj`) that are corner leaves of the vertex trees (`VisitCtx.leaf_visited`), and the
tree of a visited root has a leaf (`VisitCtx.root_leaves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

mutual
theorem RTree.visit_invOf_mem_keys : ∀ (t : RTree) {κ : ℕ} {v : Bool}, t.invOf κ = some v → κ ∈ t.keys
  | .equality cs, _, _, h => RForest.visit_invOf_mem_keys cs h
  | .crossing key _ _ c, κ, v, h => by
    simp only [RTree.invOf] at h
    split at h
    · next e => simp [RTree.keys, e]
    · exact List.mem_cons_of_mem _ (RTree.visit_invOf_mem_keys c h)
  | .readout _ _ _ _, _, _, h => by simp [RTree.invOf] at h
  | .corner _, _, _, h => by simp [RTree.invOf] at h

theorem RForest.visit_invOf_mem_keys : ∀ (cs : RForest) {κ : ℕ} {v : Bool}, cs.invOf κ = some v → κ ∈ cs.keys
  | .nil, _, _, h => by simp [RForest.invOf] at h
  | .cons t rest, κ, v, h => by
    simp only [RForest.invOf] at h
    cases ht : RTree.invOf κ t with
    | some w => exact List.mem_append_left _ (RTree.visit_invOf_mem_keys t ht)
    | none =>
      rw [ht] at h
      exact List.mem_append_right _ (RForest.visit_invOf_mem_keys rest h)
end

theorem visit_headD_false {κ : ℕ} : ∀ (ts : List RTree), (∀ T ∈ ts, ∀ v, T.invOf κ = some v → v = false) →
    (ts.map (RTree.invOf κ)).reduceOption.headD false = false
  | [], _ => rfl
  | T :: ts, h => by
    cases h₀ : T.invOf κ with
    | some w =>
      simp only [List.map_cons, h₀, List.reduceOption_cons_of_some, List.headD_cons]
      exact h T List.mem_cons_self w h₀
    | none =>
      simp only [List.map_cons, h₀, List.reduceOption_cons_of_none]
      exact visit_headD_false ts fun T' hT' => h T' (List.mem_cons_of_mem _ hT')

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- **The crossing `κQ` is a crossing by the passage.** -/
theorem kQ_inv : (r.rtrees.map (RTree.invOf V.kQ)).reduceOption.headD false = false := by
  refine visit_headD_false _ fun T hT v hv => ?_
  obtain ⟨w, hw, rest, -, hw2⟩ := c.treeQ
  have hwT : w.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw)
  have hkw : V.kQ ∈ w.2.keys := by
    rcases hw2 with h | ⟨h, -⟩ <;> rw [h] <;> simp [RTree.keys, RForest.keys]
  have hTw : T = w.2 := eq_of_nodup_flatMap c.si.keysNodup hT hwT (RTree.visit_invOf_mem_keys T hv) hkw
  subst hTw
  rcases hw2 with h | ⟨h, -⟩ <;> rw [h] at hv <;> simp [RTree.invOf, RForest.invOf] at hv <;> exact hv

/-- The corner names of the vertex trees of the record are the leaves of the matching state trees. -/
theorem cornerNames_eq : ∃ vs : List (VRec Dt), vs.Perm t.verts ∧
    (r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames = vs.flatMap fun v => v.tree.leaves := by
  obtain ⟨vs, hp, hf⟩ := c.den_verts
  refine ⟨vs, hp, ?_⟩
  have key : ∀ (l : List (VRec Dt)) (m : List (ℕ × RTree)), List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (t.C.shore v.root) v.tree (w.2.toCTree r.program nm)) l m →
      (m.map Prod.snd).flatMap RTree.cornerNames = l.flatMap fun v => v.tree.leaves := by
    intro l m h
    induction h with
    | nil => rfl
    | cons h _ ih =>
      simp only [List.map_cons, List.flatMap_cons, ih]
      congr 1
      rw [← RTree.leaves_toCTree r.program nm]
      exact (CTree.Merged.leaves_eq h.2.2).trans (CTree.leaves_clean _)
  exact key _ _ hf

/-- **The names of the corner leaves of the vertex trees are distinct.** -/
theorem names_nodup : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).Nodup := by
  obtain ⟨vs, hp, he⟩ := c.cornerNames_eq
  rw [he]
  exact (hp.flatMap_right _).nodup_iff.mpr c.hu.leaves_nodup

omit c in
theorem enum_symm (x : ℕ) (hx : x < r.graph.count) : (e (e.symm ⟨x, hx⟩)).val = x := by simp

/-- **The visited corners have distinct names.** -/
theorem names_inj : ∀ x < r.graph.count, ∀ y < r.graph.count, V.visited r x = true → V.visited r y = true →
    WBVisitKeys.isRoot r x = false → WBVisitKeys.isRoot r y = false →
    r.graph.cornerNames.getD x 0 = r.graph.cornerNames.getD y 0 → x = y := by
  intro x hx y hy hvx hvy _ _ hn
  rw [← enum_symm (e := e) x hx] at hvx hn ⊢
  rw [← enum_symm (e := e) y hy] at hvy hn ⊢
  have bx := c.black_of_csd ((c.visited_iff' _).mp hvx)
  have byy := c.black_of_csd ((c.visited_iff' _).mp hvy)
  rw [← c.den_cname _ bx, ← c.den_cname _ byy] at hn
  rw [c.hu.cname_inj _ _ bx byy hn]

theorem isRoot_root {v : VRec Dt} (hv : v ∈ t.verts) : WBVisitKeys.isRoot r (e v.root).val = true := by
  obtain ⟨vs, hp, hf⟩ := c.den_verts
  obtain ⟨w, hw, h, -⟩ := vac_forall₂_partner_right hf (hp.symm.subset hv)
  rw [h]; exact c.isRoot_of_mem hw

/-- **The name of a visited corner other than a root is a corner leaf of a vertex tree.** -/
theorem leaf_visited : ∀ x < r.graph.count, V.visited r x = true → WBVisitKeys.isRoot r x = false →
    r.graph.cornerNames.getD x 0 ∈ (r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames := by
  intro x hx hv hr
  rw [← enum_symm (e := e) x hx] at hv hr ⊢
  set y := e.symm ⟨x, hx⟩
  have hb := c.black_of_csd ((c.visited_iff' _).mp hv)
  rw [← c.den_cname _ hb]
  obtain ⟨vs, hp, he⟩ := c.cornerNames_eq
  rw [he]
  have hcov := c.hu.records.vertCover y
  obtain ⟨v', hv', hy⟩ := List.mem_flatMap.mp hcov
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
  rcases List.mem_cons.mp hy with hy | hy
  · rw [hy, c.isRoot_root hv] at hr; cases hr
  · refine List.mem_flatMap.mpr ⟨v, hp.symm.subset hv, ?_⟩
    rw [CTree.leaves_eq_items, c.hu.items v hv]
    refine List.mem_filterMap.mpr ⟨Sum.inr (t.cname y), ?_, rfl⟩
    refine List.mem_flatten.mpr ⟨t.cornerItems y, List.mem_map_of_mem hy, ?_⟩
    unfold OState.cornerItems
    rw [if_pos hb]
    exact List.mem_singleton_self _

/-- **The tree of a visited root has a leaf.** -/
theorem root_leaves : ∀ v ∈ r.vertexTrees, V.visited r v.1 = true → 0 < v.2.leaves := by
  intro v hv hvis
  rcases c.si.vertexLeaves v hv with h | h
  · exact h
  · exfalso
    have hg : WBVisitKeys.ghostRoot r v.1 = true :=
      List.any_eq_true.mpr ⟨v, hv, by simp [h, RTree.isGhostR]⟩
    unfold WBVisitKeys.visited at hvis
    rw [hg] at hvis
    simp at hvis

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
