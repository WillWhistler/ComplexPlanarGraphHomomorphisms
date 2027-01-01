module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacLocState

/-!
# The unshaded bigon on records: the context of the vacuum step from a described state (Theorem 14.10)

A record describing a state (`DenotesE`) has distinct roots of its vertex trees (`vac_roots_nodup`); the tree of the
vertex of a root `ρ` of the state is the record tree at `e ρ` (`vac_vertex_tree`), whose corner leaves are distinct.
With the shapes of the two vertices of the bigon and the faces the step touches, this gives the context `VacCtx` of
the record theorems of the vacuum step (`vac_ctx_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {t : OState Dt}

/-- **The roots of the vertex trees of a record describing a state are distinct.** -/
theorem vac_roots_nodup (hu : UInv Kt letters decs PM t) (hD : DenotesE Kt K r nm e t) :
    (r.vertexTrees.map Prod.fst).Nodup := by
  obtain ⟨vs, hvs, hF⟩ := hD.2.1.2.2.2.2.2.1
  have key : ∀ (us : List (VRec Dt)) (ws : List (ℕ × RTree)), List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (t.C.shore v.root) v.tree (w.2.toCTree r.program nm)) us ws →
      ws.map Prod.fst = us.map fun v => (e v.root).val := by
    intro us ws h
    induction h with
    | nil => rfl
    | cons h _ ih => simp [ih, h.1]
  rw [key _ _ hF]
  have aux : ∀ (l : List (Dt × List Dt)), (l.flatMap fun v => v.1 :: v.2).Nodup → (l.map Prod.fst).Nodup := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      rw [List.flatMap_cons, List.nodup_append] at h
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h.2.1⟩
      obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
      exact h.2.2 a.1 List.mem_cons_self a.1 (List.mem_flatMap.mpr ⟨b, hb, by rw [hba]; exact List.mem_cons_self⟩) rfl
  have hr : (t.verts.map VRec.root).Nodup := by
    have := aux _ hu.records.vertNodup
    simpa [List.map_map, Function.comp_def] using this
  have hr' : (vs.map VRec.root).Nodup := (hvs.map VRec.root).nodup_iff.mpr hr
  rw [show (vs.map fun v => (e v.root).val) = (vs.map VRec.root).map fun x => (e x).val by simp]
  exact hr'.map (fun a b h => e.injective (Fin.ext h))

/-- **The record tree at a root of the state**: matched by the tree of the state's vertex. -/
theorem vac_vertex_tree (hD : DenotesE Kt K r nm e t) {v : VRec Dt} (hv : v ∈ t.verts) :
    ∃ w ∈ r.vertexTrees, w.1 = (e v.root).val ∧
      CTree.Matches Kt (t.C.shore v.root) v.tree (w.2.toCTree r.program nm) := by
  obtain ⟨vs, hvs, hF⟩ := hD.2.1.2.2.2.2.2.1
  obtain ⟨w, hw, h⟩ := vac_forall₂_partner_right hF (hvs.symm.subset hv)
  exact ⟨w, hw, h.1.symm, h.2⟩

/-- **The corner leaves of the record tree at a root of the state are distinct.** -/
theorem vac_cornerNames_nodup (hu : UInv Kt letters decs PM t) {v : VRec Dt} (hv : v ∈ t.verts) {w : ℕ × RTree}
    (hm : CTree.Matches Kt (t.C.shore v.root) v.tree (w.2.toCTree r.program nm)) : w.2.cornerNames.Nodup := by
  rw [← RTree.leaves_toCTree r.program nm, CTree.leaves_eq_items, ← hm.1.1, ← CTree.leaves_eq_items]
  exact (List.nodup_flatMap.mp hu.leaves_nodup).1 v hv

/-- **The context of the vacuum step.** -/
theorem vac_ctx_of (hu : UInv Kt letters decs PM t) (hD : DenotesE Kt K r nm e t) (hs : StageInv K letters r)
    {i kb kz : ℕ} {ps : StripStack} {v : VRec Dt} (hv : v ∈ t.verts) (hφ : r.graph.vacPhi i = (e v.root).val)
    (hshape : VisitShape r i (r.graph.vacPhi i) kb kz ps) (hkb : kb = r.vacCorner i) (hsite : VacSite r i) :
    VacCtx K letters r i kb kz ps := by
  obtain ⟨w, hw, hw1, hm⟩ := vac_vertex_tree hD hv
  have hroots := vac_roots_nodup hu hD
  refine ⟨hs, hsite, hshape, hkb, ?_, hroots, ?_⟩
  · rw [hφ, ← hw1]; exact List.mem_map_of_mem hw
  · rw [hφ, ← hw1, Record.wbTreeAt_eq hroots hw]
    exact vac_cornerNames_nodup hu hv hm

end Ctx

end SymPlGH.Paper.Section14Record
