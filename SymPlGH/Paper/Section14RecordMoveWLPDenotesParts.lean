module

public import SymPlGH.Paper.Section14RecordMoveWLPDenotes
public import SymPlGH.Paper.Section14OpenUnmarkedStripInv
public import SymPlGH.Paper.Section14OpenUnmarkedLiftValue

/-!
# Pieces of the description after the move at an unshaded doubled leaf (Lemma 14.11)

From the description of the stripped state before the move: the trees of the vertices correspond to the records of
the state (`wlp_vertex_of_state`, `wlp_state_of_vertex`); the legs of the trees of the other vertices and of the
hanging trees off the edges of the leaf are none of the legs the move removes or adds (`wlp_rest_legs_off`,
`wlp_stretch_legs_off`), so the renaming fixes them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Source.Permutation

section Parts

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv Kt letters decs PM c) {pl : LeafPlan Dt} (dat : LeafData Kt decs c pl)

/-- The vertex relation of a description. -/
abbrev VertRel (Kt : OpenKit) (c : OState Dt) {m : ℕ} (e : Dt ≃ Fin m) (ws : WordProgram) (nm : Naming)
    (v : VRec Dt) (w : ℕ × RTree) : Prop :=
  (e v.root).val = w.1 ∧ CTree.Matches Kt (c.C.shore v.root) v.tree (w.2.toCTree ws nm)

/-- **A record of the state has a tree of the record.** -/
theorem wlp_vertex_of_state {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    (hvs : ∃ vs : List (VRec Dt), vs.Perm c.strip.verts ∧ List.Forall₂ (VertRel Kt c e r.program nm) vs r.vertexTrees)
    {u : VRec Dt} (hu : u ∈ c.verts) : ∃ w ∈ r.vertexTrees, VertRel Kt c e r.program nm (stripV u) w := by
  obtain ⟨vs, hp, hf⟩ := hvs
  have hm : stripV u ∈ vs := hp.mem_iff.mpr (by rw [strip_verts]; exact List.mem_map_of_mem hu)
  exact forall₂_exists_of_mem_left hf _ hm

/-- **A tree of the record is the tree of a record of the state.** -/
theorem wlp_state_of_vertex {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    (hvs : ∃ vs : List (VRec Dt), vs.Perm c.strip.verts ∧ List.Forall₂ (VertRel Kt c e r.program nm) vs r.vertexTrees)
    {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) : ∃ u ∈ c.verts, VertRel Kt c e r.program nm (stripV u) w := by
  obtain ⟨vs, hp, hf⟩ := hvs
  obtain ⟨v, hv, hrel⟩ := forall₂_exists_left hf w hw
  have hv' : v ∈ c.strip.verts := hp.subset hv
  rw [strip_verts] at hv'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
  exact ⟨u, hu, hrel⟩

include inv dat in
/-- **The trees of the other vertices read none of the legs the move removes or adds.** -/
theorem wlp_rest_legs_off {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    (hvs : ∃ vs : List (VRec Dt), vs.Perm c.strip.verts ∧ List.Forall₂ (VertRel Kt c e r.program nm) vs r.vertexTrees)
    {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) (h₁ : w.1 ≠ (e pl.d).val) (h₂ : w.1 ≠ (e (c.lpR₂ pl)).val) :
    ∀ x ∈ (w.2.toCTree r.program nm).legs,
      x ∉ stackSecond pl.ps ++ (stackFirst pl.ps ++ (intervalLegs (c.lpInterval pl) ++ (pl.y' ++ pl.n))) := by
  obtain ⟨u, hu, hroot, hmatch⟩ := wlp_state_of_vertex hvs hw
  have hur : u ∈ pl.restV := by
    rw [dat.verts] at hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact absurd hroot.symm (by simpa [stripV, OState.lpH] using h₂)
    rcases List.mem_cons.mp hu with rfl | hu
    · exact absurd hroot.symm (by simpa [stripV, OState.lpU] using h₁)
    · exact hu
  intro x hx
  rw [← hmatch.1.legs] at hx
  exact dat.rest_tree_off inv hur (by simpa [stripV, CTree.legs_stripMarks] using hx)

include inv in
/-- A dart of a shaded face lies on a black face. -/
theorem mem_blacks_of_colour {x : Dt} (hx : c.C.faceColour x = true) : x ∈ c.blacks.flatten := by
  have hc := inv.records.face_cover x
  simp only [List.flatten_append, List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · exact hc
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hc
    have := (inv.records.whiteCycle L hL).2 x hxL
    rw [hx] at this; exact absurd this (by decide)
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hc
    have := (inv.records.outerCycle L hL).2 x hxL
    rw [hx] at this; exact absurd this (by decide)

include inv dat in
/-- **The hanging trees off the edges of the leaf read none of the legs the move removes or adds.** -/
theorem wlp_stretch_legs_off {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    (hfr : ∀ x, List.Forall₂ (FringeRel Kt r.program nm) (c.fringes x) (r.stretchAt (e x).val))
    (hC : ∀ x, c.C.faceColour x = r.graph.shaded.getD (e x) false)
    (hsh : ∀ s ∈ r.stretches, r.graph.shaded.getD s.1 false = true)
    {x : Dt} (h₁ : x ≠ c.S.right pl.d) (h₂ : x ≠ c.S.left pl.d) {t : Bool × RTree} (ht : t ∈ r.stretchAt (e x).val) :
    ∀ y ∈ (t.2.toCTree r.program nm).legs,
      y ∉ stackSecond pl.ps ++ (stackFirst pl.ps ++ (intervalLegs (c.lpInterval pl) ++ (pl.y' ++ pl.n))) := by
  have hne : r.stretchAt (e x).val ≠ [] := List.ne_nil_of_mem ht
  have hshx : r.graph.shaded.getD (e x) false = true := by
    unfold Record.stretchAt at hne
    cases hl : r.stretches.lookup (e x).val with
    | none => rw [hl] at hne; exact absurd rfl hne
    | some v =>
      obtain ⟨s, hs, hs₁, -⟩ : ∃ s ∈ r.stretches, s.1 = (e x).val ∧ s.2 = v :=
        ⟨((e x).val, v), mem_of_lookup_some hl, rfl, rfl⟩
      rw [← hs₁]; exact hsh s hs
  have hb := mem_blacks_of_colour inv (by rw [hC]; exact hshx)
  obtain ⟨f, hf, hrel⟩ := forall₂_exists_left (hfr x) t ht
  intro y hy
  rw [← hrel.2.1.legs] at hy
  refine dat.fringe_off inv hb h₁ h₂ ?_
  exact List.mem_flatMap.mpr ⟨f, hf, hy⟩

end Parts

end SymPlGH.Paper.Section14Record
