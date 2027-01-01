module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitSpotB

/-!
# The unshaded bigon on records: the place of the visit (Theorem 14.10, `The diagram`)

In the context of the visit the rotations of the contents number at most one for each item and one for each face
(`VisitCtx.rots`), and the record is at a place as `VisitSpot` says (`VisitCtx.visitSpot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

theorem range_map_getD {α β : Type} (g : α → β) (l : List α) (x : α) :
    (List.range l.length).map (fun i => g (l.getD i x)) = l.map g := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h₂)]

theorem shift_le (r : Record) (V : WBVisitKeys) (C : List (RItem × RItem)) (O N : List RItem) :
    V.shift r C O N ≤ O.length := by
  unfold WBVisitKeys.shift
  split
  · exact Nat.zero_le _
  · exact List.findIdx_le_length

theorem faceRots_le (r : Record) (V : WBVisitKeys) (fi : ℕ) :
    V.faceRots r fi ≤ (Record.faceReading (WBVisitKeys.faceAt r fi)).length + 1 := by
  unfold WBVisitKeys.faceRots
  have := shift_le r V (V.faceCups r (WBVisitKeys.faceAt r fi)) (Record.faceReading (WBVisitKeys.faceAt r fi))
    (Record.faceReading (V.faceAfter r (WBVisitKeys.faceAt r fi)))
  split <;> omega

theorem sum_map_le {α : Type} (f g : α → ℕ) : ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_map_le f g l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    omega

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

section Ctx

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
  {t t' : OState Dt} {pl : VisitPlan Dt} {V : WBVisitKeys} {d : Dt}

namespace VisitCtx

variable (c : VisitCtx Kt K letters decs PM r nm e t t' pl V d)
include c

/-- The faces of the record are at most as many as the darts. -/
theorem faces_le : r.faces.length ≤ r.graph.count := by
  have hnd := c.si.facesNodup.1
  have hsub : r.faces.flatMap Prod.fst ⊆ List.range r.graph.count := fun i hi => by
    obtain ⟨f, hf, hi⟩ := List.mem_flatMap.mp hi
    exact List.mem_range.mpr (c.si.facesNodup.2.1 f hf i hi)
  have h1 := (hnd.subperm hsub).length_le
  rw [List.length_range] at h1
  have h2 : r.faces.length ≤ (r.faces.flatMap Prod.fst).length := by
    rw [List.length_flatMap]
    have : ∀ f ∈ r.faces, 1 ≤ f.1.length := by
      intro f hf
      have hcyc := (c.visit_face_facts hf).2.1
      have := hcyc.length_pos
      rw [vac_dartsOf_length e f.1 (c.si.facesNodup.2.1 f hf)] at this
      omega
    calc r.faces.length = (r.faces.map fun _ => 1).sum := by simp
      _ ≤ (r.faces.map fun f => f.1.length).sum := sum_map_le _ _ _ this
  omega

/-- **The rotations of the contents number at most one for each item and one for each face.** -/
theorem rots : ((List.range r.faces.length).map (V.faceRots r)).sum ≤
    r.graph.count + 1 + (2 * r.treeCrossings + r.treeReadouts) := by
  have h1 := sum_map_le (V.faceRots r) (fun fi => (Record.faceReading (WBVisitKeys.faceAt r fi)).length + 1)
    (List.range r.faces.length) (fun fi _ => faceRots_le r V fi)
  have h2 : ((List.range r.faces.length).map
      fun fi => (Record.faceReading (WBVisitKeys.faceAt r fi)).length + 1).sum = r.items + r.faces.length := by
    unfold WBVisitKeys.faceAt
    rw [range_map_getD (fun f => (Record.faceReading f).length + 1) r.faces, Record.items_eq_length]
    unfold Record.allItems
    rw [List.length_flatMap]
    simp only [Record.faceReading, List.length_flatten, List.map_reverse, List.sum_reverse]
    rw [List.sum_map_add]
    simp
  have h3 := Record.items_le r c.si.keyed
  have h4 := c.faces_le
  omega

/-- **The place of the visit on the record** (proof of Theorem 14.10, `The diagram`). -/
theorem visitSpot : VisitSpot r V where
  code := c.dartCodeFromMap
  host_lt := c.host_lt
  host_nodup := c.host_nodup
  host_half := c.host_half
  PQ_lt := c.hP
  kQ_inv := c.kQ_inv
  b_fresh := c.hb
  roots_lt := c.roots_lt
  roots_nodup := c.rec_roots_nodup
  names_nodup := c.names_nodup
  names_inj := c.names_inj
  leaf_visited := c.leaf_visited
  root_leaves := c.root_leaves
  reading := fun _ hfi => c.readingSpot' hfi
  rots := c.rots

end VisitCtx

end Ctx

end SymPlGH.Paper.Section14Record
