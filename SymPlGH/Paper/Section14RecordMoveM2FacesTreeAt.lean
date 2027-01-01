module

public import SymPlGH.Paper.Section14RecordMoveM2FacesReroot
public import SymPlGH.Paper.Section14RecordMoveM2Applies

/-!
# The tree of the vertex of a dart (Lemma 14.8)

The vertex tree that a record finds at a dart (`Record.treeAt`, the first tree whose root lies on the vertex of the
dart) is the tree of the record of the vertex of that dart in the state it describes (`treeAt_of_vertex`). With the
re-rooting of the trees (`rerootAt_items`) this gives the contour of the re-rooted tree of a vertex
(`rerootAt_items_of_denotes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]

/-- Two distinct members of a list whose lists are read without repetition have disjoint lists. -/
theorem disjoint_of_flatMap_nodup {α β : Type} (f : α → List β) :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → ∀ x ∈ f a, x ∈ f b → a = b ∨ False
  | [], _, _, _, ha, _, _, _, _ => absurd ha List.not_mem_nil
  | y :: l, h, a, b, ha, hb, x, hxa, hxb => by
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.mp ha with hay | hal
    · subst hay
      rcases List.mem_cons.mp hb with hby | hbl
      · exact Or.inl hby.symm
      · exact Or.inr (h.2.2 x hxa x (List.mem_flatMap.mpr ⟨b, hbl, hxb⟩) rfl)
    · rcases List.mem_cons.mp hb with hby | hbl
      · subst hby
        exact Or.inr (h.2.2 x hxb x (List.mem_flatMap.mpr ⟨a, hal, hxa⟩) rfl)
      · exact disjoint_of_flatMap_nodup f h.2.1 hal hbl x hxa hxb

/-- The darts of a vertex record of the state are those on the cycle of the rotation through its root. -/
theorem vertex_sameCycle_iff {st : OState D} (hu : UInv Kt letters decs PM st) {u : VRec D} (hu' : u ∈ st.verts)
    (x : D) : st.S.left.SameCycle u.root x ↔ x ∈ u.root :: u.ds := by
  have cyc := hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')
  constructor
  · intro h
    exact cyc.mem_of_sameCycle List.mem_cons_self h.inv
  · intro h
    exact Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem List.mem_cons_self h)

/-- **The record finds the tree of the vertex of a dart.** -/
theorem treeAt_of_vertex {r : Record} {st : OState D} (hu : UInv Kt letters decs PM st) (e : D ≃ Fin r.graph.count)
    (hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0) {P : VRec D → ℕ × RTree → Prop}
    {vs : List (VRec D)} (hperm : vs.Perm st.verts)
    (h2 : List.Forall₂ (fun (v : VRec D) (w : ℕ × RTree) => (e v.root).val = w.1 ∧ P v w) vs r.vertexTrees)
    {v : VRec D} (hv : v ∈ st.verts) {x : D} (hx : x ∈ v.root :: v.ds) :
    ∃ tr, r.treeAt (e x).val = ((e v.root).val, tr) ∧ ((e v.root).val, tr) ∈ r.vertexTrees ∧
      P v ((e v.root).val, tr) := by
  have hnd : (st.verts.flatMap fun u => u.root :: u.ds).Nodup := by
    have := hu.records.vertNodup
    simpa [List.flatMap_map] using this
  have hnd' : (vs.flatMap fun u => u.root :: u.ds).Nodup := (List.Perm.flatMap_right (fun u : VRec D => u.root :: u.ds) hperm).nodup_iff.mpr hnd
  -- the predicate of the search holds at a pair exactly for the record of `v`
  have key : ∀ u ∈ vs, r.atVertex (e u.root).val (e x).val = true ↔ u = v := by
    intro u hu'
    have hu'' := hperm.mem_iff.mp hu'
    constructor
    · intro h
      obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
      rw [beq_iff_eq] at hk
      have hf : ∀ z, r.graph.L (e z).val = (e (st.S.left z)).val := fun z => (hL z).symm
      rw [show r.graph.L = DartCode.L r.graph from rfl] at hk
      rw [iterate_read' e hf k u.root] at hk
      have hxu : x = (st.S.left ^ k) u.root := (e.injective (Fin.ext hk)).symm
      have hmem : x ∈ u.root :: u.ds := (vertex_sameCycle_iff hu hu'' x).mp ⟨k, by rw [hxu]; simp⟩
      rcases disjoint_of_flatMap_nodup (fun u : VRec D => u.root :: u.ds) hnd hu'' hv x hmem hx with h | h
      · exact h
      · exact h.elim
    · rintro rfl
      exact sameCycle_code_of_left e hL ((vertex_sameCycle_iff hu hv x).mpr hx)
  have hvvs : v ∈ vs := hperm.mem_iff.mpr hv
  have hvnd : vs.Nodup := by
    refine List.Nodup.of_map (fun u : VRec D => u.root :: u.ds) ?_
    have hpw := (List.nodup_flatten.mp (by simpa [List.flatMap_def] using hnd')).2
    refine hpw.imp_of_mem fun {a b} ha _ hd => ?_
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
    intro hab
    rw [← hab] at hd
    exact hd List.mem_cons_self List.mem_cons_self
  clear hperm
  unfold Record.treeAt
  generalize r.vertexTrees = W at h2 ⊢
  induction h2 with
  | nil => exact absurd hvvs List.not_mem_nil
  | @cons u w us ws huw _ ih =>
    by_cases huv : u = v
    · subst huv
      refine ⟨w.2, ?_, ?_, ?_⟩
      · rw [List.find?_cons_of_pos (by rw [← huw.1]; exact (key u List.mem_cons_self).mpr rfl)]
        rw [huw.1]
        rfl
      · rw [huw.1]; exact List.mem_cons_self
      · rw [huw.1]; exact huw.2
    · have hv' : v ∈ us := (List.mem_cons.mp hvvs).resolve_left (Ne.symm huv)
      have hnd'' : (us.flatMap fun u => u.root :: u.ds).Nodup := by
        rw [List.flatMap_cons] at hnd'
        exact (List.nodup_append.mp hnd').2.1
      obtain ⟨tr, h₁, h₂, h₃⟩ := ih hnd'' (fun u' hu' => key u' (List.mem_cons_of_mem _ hu')) hv'
        (List.nodup_cons.mp hvnd).2
      refine ⟨tr, ?_, List.mem_cons_of_mem _ h₂, h₃⟩
      rw [List.find?_cons_of_neg (by
        rw [← huw.1]; intro h; exact huv ((key u List.mem_cons_self).mp (by simpa using h)))]
      exact h₁

end SymPlGH.Paper.Section14Record
