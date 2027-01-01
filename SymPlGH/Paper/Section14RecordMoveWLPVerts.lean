module

public import SymPlGH.Paper.Section14RecordMoveWLPHubTree

/-!
# The trees of the vertices after the move at an unshaded doubled leaf (Lemma 14.11)

After the move the vertices of the open state are the hub, rooted at the corner `P_z` it keeps, and the vertices
other than the hub and the leaf (`LeafData.frameD_verts`); in the record they are the hub and the trees of the other
vertices, their root darts numbered by rank (`Record.leafVertexTrees`). When the old trees agree and the new tree of
the hub agrees, the new trees agree in some order (`wlp_verts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem forall₂_filter' {α β : Type} {P : α → β → Prop} {p : α → Bool} {q : β → Bool} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ P l l' → (∀ a b, P a b → p a = q b) →
      List.Forall₂ P (l.filter p) (l'.filter q)
  | [], [], _, _ => List.Forall₂.nil
  | a :: l, b :: l', List.Forall₂.cons h hs, hpq => by
    simp only [List.filter_cons, hpq a b h]
    split
    · exact List.Forall₂.cons h (forall₂_filter' hs hpq)
    · exact forall₂_filter' hs hpq

theorem forall₂_filterMap_map {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} {f : α → Option γ}
    {g : β → δ} : ∀ {l : List α} {l' : List β}, List.Forall₂ P l l' →
      (∀ a b, P a b → a ∈ l → b ∈ l' → ∃ c, f a = some c ∧ Q c (g b)) →
      List.Forall₂ Q (l.filterMap f) (l'.map g)
  | [], [], _, _ => List.Forall₂.nil
  | a :: l, b :: l', List.Forall₂.cons h hs, hfg => by
    obtain ⟨c, hc, hq⟩ := hfg a b h List.mem_cons_self List.mem_cons_self
    rw [List.filterMap_cons, hc, List.map_cons]
    exact List.Forall₂.cons hq (forall₂_filterMap_map hs fun a' b' h' ha' hb' =>
      hfg a' b' h' (List.mem_cons_of_mem _ ha') (List.mem_cons_of_mem _ hb'))

theorem pullTo_of_root {D E : Type} {f : E ↪ D} {v : VRec D} {y : E} (hy : f y = v.root) :
    v.pullTo f = some ⟨y, pullList f v.ds, v.tree⟩ := by
  unfold VRec.pullTo
  rw [← hy, pullList_cons_image]

/-- The record with its tree made trivial at the marks. -/
def stripV {D : Type} (v : VRec D) : VRec D := ⟨v.root, v.ds, CTree.stripMarks v.tree⟩

theorem pullTo_strip {D E : Type} (f : E ↪ D) (v : VRec D) :
    (v.pullTo f).map stripV = (stripV v).pullTo f := by
  simp only [VRec.pullTo, stripV]
  cases pullList f (v.root :: v.ds) <;> rfl

theorem strip_verts {D : Type} [Fintype D] [DecidableEq D] (st : OState D) :
    st.strip.verts = st.verts.map stripV := rfl

section Verts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt} (inv : StateInv Kt letters decs PM c)
  {pl : LeafPlan Dt} (dat : LeafData Kt decs c pl) (move : LeafAt c.S c.OuterP c.markedP pl.d)

include inv dat in
/-- The roots of the other vertices are neither the corner `P_x` of the hub nor the dart of the leaf. -/
theorem LeafData.rest_roots {v : VRec Dt} (hv : v ∈ pl.restV) : v.root ≠ c.lpR₂ pl ∧ v.root ≠ pl.d := by
  have hnd := inv.records.vertNodup
  rw [dat.verts] at hnd
  simp only [List.map_cons, List.flatMap_cons, OState.lpH, OState.lpU] at hnd
  have hm : v.root ∈ (pl.restV.map fun v => (v.root, v.ds)).flatMap fun v => v.1 :: v.2 :=
    List.mem_flatMap.mpr ⟨(v.root, v.ds), List.mem_map_of_mem hv, List.mem_cons_self⟩
  set Rest := (pl.restV.map fun v => (v.root, v.ds)).flatMap fun v => v.1 :: v.2
  rw [List.cons_append, List.nodup_cons] at hnd
  refine ⟨fun e => hnd.1 (by rw [← e]; simp [hm]), fun e => ?_⟩
  have h₂ := List.Nodup.of_append_right hnd.2
  simp only [List.cons_append, List.nodup_cons] at h₂
  exact h₂.1 (by rw [← e]; simp [hm])

include inv dat in
/-- **The trees of the vertices after the move match** with those of the record after the move, in some order. -/
theorem wlp_verts {r : Record} {nm : Naming} (e : Dt ≃ Fin r.graph.count)
    (hL : ∀ x, (e (c.S.left x)).val = r.graph.left.getD (e x) 0)
    (hR : ∀ x, (e (c.S.right x)).val = r.graph.right.getD (e x) 0)
    (hvs : ∃ vs : List (VRec Dt), vs.Perm c.strip.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (c.C.shore v.root) v.tree (w.2.toCTree r.program nm))
        vs r.vertexTrees)
    {m : ℕ} (e' : (move.cut c.C).Dart ≃ Fin m)
    (he' : ∀ y, (e' y).val = r.graph.leafRank (e pl.d) (e ((move.cut c.C).flag y)))
    (ws' : WordProgram) (nm' : Naming) (hub : RTree)
    (hhub : CTree.Matches Kt (c.C.shore (c.lpKi pl)) (CTree.stripMarks (.copy (CForest.ofList (pl.Tdec ++ pl.Th))))
      (hub.toCTree ws' nm'))
    (hrest : ∀ w ∈ r.vertexTrees, w.1 ≠ (e pl.d).val → w.1 ≠ r.graph.leafR₂ (e pl.d) →
      w.2.toCTree ws' nm' = w.2.toCTree r.program nm) :
    ∃ vs' : List (VRec (move.cut c.C).Dart), vs'.Perm (c.lpNext Kt move).strip.verts ∧
      List.Forall₂ (fun (v : VRec (move.cut c.C).Dart) (w : ℕ × RTree) =>
        (e' v.root).val = w.1 ∧ CTree.Matches Kt ((move.cut c.C).colouring.shore v.root) v.tree
          (w.2.toCTree ws' nm')) vs'
        (r.leafVertexTrees (e pl.d) hub) := by
  obtain ⟨vs, hp, hf⟩ := hvs
  have r₂e : r.graph.leafR₂ (e pl.d) = (e (c.lpR₂ pl)).val := by
    unfold DartCode.leafR₂ OState.lpR₂
    rw [show r.graph.L (e pl.d) = (e (c.S.left pl.d)).val from (hL _).symm,
      show r.graph.R (e (c.S.left pl.d)) = _ from (hR _).symm]
  have inj : ∀ a b : Dt, (e a).val = (e b).val ↔ a = b := fun a b =>
    ⟨fun h => e.injective (Fin.ext h), fun h => h ▸ rfl⟩
  set F : VRec Dt → Bool := fun v =>
    !(decide ((e v.root).val = (e pl.d).val) || decide ((e v.root).val = r.graph.leafR₂ (e pl.d))) with hF
  set G : ℕ × RTree → Bool := fun v =>
    !(decide (v.1 = (e pl.d).val) || decide (v.1 = r.graph.leafR₂ (e pl.d))) with hG
  have hfF := forall₂_filter' (p := F) (q := G) hf fun a b h => by simp only [hF, hG, h.1]
  have hFrest : (c.strip.verts).filter F = pl.restV.map stripV := by
    rw [strip_verts, dat.verts, List.map_cons, List.map_cons, List.filter_cons, List.filter_cons]
    have h₁ : F (stripV (c.lpH pl)) = false := by simp [hF, stripV, OState.lpH, r₂e]
    have h₂ : F (stripV (c.lpU pl)) = false := by simp [hF, stripV, OState.lpU]
    rw [if_neg (by simp [h₁]), if_neg (by simp [h₂]), List.filter_eq_self.mpr]
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have := LeafData.rest_roots inv dat hu
    simp [hF, stripV, r₂e, inj, this.1, this.2]
  have hpF : (vs.filter F).Perm (pl.restV.map stripV) := hFrest ▸ hp.filter F
  -- the hub after the move
  obtain ⟨yH, hyH⟩ := dat.surv_hub inv move (x := c.lpKi pl) List.mem_cons_self
  have hubE : (stripV (c.lpH' pl)).pullTo (move.cut c.C).flag = some ⟨yH, pullList (move.cut c.C).flag pl.dsH,
      CTree.stripMarks (.copy (CForest.ofList (pl.Tdec ++ pl.Th)))⟩ :=
    pullTo_of_root (v := stripV (c.lpH' pl)) hyH
  have hverts : (c.lpNext Kt move).strip.verts = ((c.lpH' pl :: pl.restV).map stripV).filterMap
      (VRec.pullTo (move.cut c.C).flag) := by
    rw [strip_verts]
    show ((c.lpH' pl :: pl.restV).filterMap (VRec.pullTo (move.cut c.C).flag)).map stripV = _
    rw [List.map_filterMap, List.filterMap_map]
    exact List.filterMap_congr rfl fun v _ => pullTo_strip (move.cut c.C).flag v
  rw [hverts, List.map_cons, List.filterMap_cons, hubE]
  refine ⟨_ :: (vs.filter F).filterMap (VRec.pullTo (move.cut c.C).flag), List.Perm.cons _ (hpF.filterMap _), ?_⟩
  refine List.Forall₂.cons ⟨?_, by rw [(move.cut c.C).shore, hyH]; exact hhub⟩ ?_
  · rw [he', hyH, leafKi_enum e hL hR]
    rfl
  · refine forall₂_filterMap_map hfF fun a b h ha hb => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (hpF.mem_iff.mp ha)
    obtain ⟨y, hy⟩ := dat.surv_rest inv move hu (x := u.root) List.mem_cons_self
    refine ⟨_, pullTo_of_root (v := stripV u) hy, ?_, ?_⟩
    · show (e' y).val = r.graph.leafRank (e pl.d) b.1
      rw [he', hy, ← h.1]
      rfl
    · have hbm := List.mem_filter.mp hb
      have hG' : G b = true := hbm.2
      simp only [hG, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hG'
      show CTree.Matches Kt ((move.cut c.C).colouring.shore y) (stripV u).tree (b.2.toCTree ws' nm')
      rw [hrest b hbm.1 hG'.1 hG'.2, (move.cut c.C).shore, hy]
      exact h.2

end Verts

end SymPlGH.Paper.Section14Record
