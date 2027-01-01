module

public import SymPlGH.Paper.Section14RecordMoveWLPHubMatch
public import SymPlGH.Paper.Section14RecordMoveWLPBeyondLegs

/-!
# The hub before and after the move, from the description of the state (Lemma 14.11)

The tree of the hub in the record (its root dart `P_x`) matches the tree of the hub in the stripped state; with the
cleared shape of the record's hub (`hubSplit`) the leaf of `P_i` is the corner leaf of `P_z`, the stack of `P_i` is the
crossing by `U`, and the hub after the move matches (`wlp_hub_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem forall₂_exists_of_mem_left {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ R l l' → ∀ a ∈ l, ∃ b ∈ l', R a b
  | [], [], .nil, _, ha => by simp at ha
  | a :: l, b :: l', .cons h t, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, List.mem_cons_self .., h⟩
    · obtain ⟨b', hb', h'⟩ := forall₂_exists_of_mem_left t x hx
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

/-- The tree of a vertex at its root dart, when the root darts are distinct. -/
theorem vertexTreeAt_of_mem {r : Record} (hvk : (r.vertexTrees.map Prod.fst).Nodup) {w : ℕ × RTree}
    (hw : w ∈ r.vertexTrees) : r.vertexTreeAt w.1 = w.2 := by
  unfold Record.vertexTreeAt
  suffices h : ∀ l : List (ℕ × RTree), (l.map Prod.fst).Nodup → w ∈ l → l.lookup w.1 = some w.2 by
    rw [h _ hvk hw]; rfl
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons x l ih =>
    intro hnd hm
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [List.lookup]
    · have hne : w.1 ≠ x.1 := fun e => hnd.1 (e ▸ List.mem_map_of_mem hm)
      simp only [List.lookup, show (w.1 == x.1) = false from beq_false_of_ne hne]
      exact ih hnd.2 hm

section Hub

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv Kt letters decs PM c) {pl : LeafPlan Dt} (dat : LeafData Kt decs c pl)

include dat in
/-- **The hub of the record before the move matches the hub of the stripped state.** -/
theorem wlp_hub_old {r : Record} {nm : Naming} (e : Dt ≃ Fin r.graph.count)
    (hvs : ∃ vs : List (VRec Dt), vs.Perm c.strip.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (c.C.shore v.root) v.tree (w.2.toCTree r.program nm))
        vs r.vertexTrees)
    (hvk : (r.vertexTrees.map Prod.fst).Nodup) :
    CTree.Matches Kt (c.C.shore (c.lpR₂ pl)) (CTree.stripMarks (c.lpH pl).tree)
      ((r.vertexTreeAt (e (c.lpR₂ pl)).val).toCTree r.program nm) := by
  obtain ⟨vs, hp, hf⟩ := hvs
  have hm : stripV (c.lpH pl) ∈ vs := hp.mem_iff.mpr (by
    rw [strip_verts]; exact List.mem_map_of_mem dat.mem_h)
  obtain ⟨w, hw, hroot, hmatch⟩ := forall₂_exists_of_mem_left hf _ hm
  have e₁ : r.vertexTreeAt (e (c.lpR₂ pl)).val = w.2 := by
    rw [show (e (c.lpR₂ pl)).val = w.1 from hroot]; exact vertexTreeAt_of_mem hvk hw
  rw [e₁]
  exact hmatch

include inv dat in
/-- **The hub facts**: the leaf of `P_i` is the corner leaf of `P_z`, the stack of `P_i` is the crossing by `U`, and
the hub after the move matches the record's new tree of the hub. -/
theorem wlp_hub_facts {r : Record} {nm : Naming} (e : Dt ≃ Fin r.graph.count)
    (hvs : ∃ vs : List (VRec Dt), vs.Perm c.strip.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (c.C.shore v.root) v.tree (w.2.toCTree r.program nm))
        vs r.vertexTrees)
    (hvk : (r.vertexTrees.map Prod.fst).Nodup) {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (e (c.lpR₂ pl)).val) = some (U, cz, th))
    {ws' : WordProgram} {nm' : Naming} (hth : th.toCForest ws' nm' = th.toCForest r.program nm)
    (ro : Option (ℕ × ℕ × ℕ))
    (hdec : (pl.Tdec = [] ∧ ro = none ∧ ∀ t ∈ (th.toCForest r.program nm).toList, ¬ CTree.IsCopy t) ∨
      ∃ key k p n, pl.Tdec = [.decoder k n] ∧ ro = some (key, k, p) ∧
        (RTree.readout key k p 0).toCTree ws' nm' = .decoder k n) (s : Bool) :
    c.cname (c.lpKi pl) = cz ∧ StackIsCrossing r.program nm pl.ps U ∧
      CTree.Matches Kt s (CTree.stripMarks (.copy (CForest.ofList (pl.Tdec ++ pl.Th))))
        ((hubAfter ro th).toCTree ws' nm') := by
  have hold := (wlp_hub_old dat e hvs hvk).2
  have hPi := inv.cname_mark _ (dat.black_ki inv)
  exact wlp_hub_match hPi hs hold hth pl.Tdec ro hdec

end Hub

end SymPlGH.Paper.Section14Record
