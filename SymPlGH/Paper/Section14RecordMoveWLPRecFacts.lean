module

public import SymPlGH.Paper.Section14RecordMoveWLPContent
public import SymPlGH.Paper.Section14RecordMoveWLPFaceLegs
public import SymPlGH.Paper.Section14RecordMoveWLPLetters

/-!
# Facts of the record around the move at an unshaded doubled leaf (Lemma 14.11)

The items of the readings refer to the program and have keys other than the new key (`item_node_key`); after the
move the legs of an old item are its old legs renamed (`readingLegs_wlp`); the face holding a dart is the face of the
record that contains it (`faceWith_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

mutual
theorem RTree.ritems_node_below {b : ℕ} : ∀ (t : RTree), t.NodesBelow b → ∀ it ∈ t.ritems, it.node < b
  | .equality cs, h, it, hit => RForest.ritems_node_below cs h it hit
  | .crossing key p inv c, h, it, hit => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · exact h.1
    · exact RTree.ritems_node_below c h.2 it hit
    · exact h.1
  | .readout key k p dd, h, it, hit => by
    simp only [RTree.ritems, List.mem_singleton] at hit
    subst hit; exact h
  | .corner _, _, it, hit => by simp [RTree.ritems] at hit

theorem RForest.ritems_node_below {b : ℕ} : ∀ (cs : RForest), cs.NodesBelow b → ∀ it ∈ cs.ritems, it.node < b
  | .nil, _, it, hit => by simp [RForest.ritems] at hit
  | .cons t rest, h, it, hit => by
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · exact RTree.ritems_node_below t h.1 it hit
    · exact RForest.ritems_node_below rest h.2 it hit
end

variable {r : Record}

/-- **The items of the readings refer to the program and do not have the new key.** -/
theorem item_node_key (htb : ∀ t ∈ r.trees, t.NodesBelow r.program.length)
    (hit₀ : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems) {it : RItem} (hit : it ∈ r.allItems) :
    it.node < r.program.length ∧ it.key ≠ r.freshKey := by
  refine ⟨?_, fun e => ?_⟩
  · obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hit₀ it hit)
    exact RTree.ritems_node_below t (htb t ht) it hit'
  · have : r.freshKey ≤ ((r.trees.flatMap RTree.keys) ++ r.allItems.map RItem.key).foldr max 0 :=
      le_foldr_max_of_mem (List.mem_append_right _ (List.mem_map.mpr ⟨it, hit, e⟩))
    unfold Record.freshKey at this
    omega

theorem mem_allItems_entry {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {its : List RItem} (hits : its ∈ f.2.1)
    {it : RItem} (hit : it ∈ its) : it ∈ r.allItems :=
  List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩

/-- **The legs of items of an old face after the move**: the old legs, renamed. -/
theorem readingLegs_wlp (htb : ∀ t ∈ r.trees, t.NodesBelow r.program.length)
    (hit₀ : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems) (more : WordProgram) (nm : Naming) (n : List ℕ)
    (σ : ℕ → ℕ) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {its : List RItem} (hits : its ∈ f.2.1)
    (l : List RItem) (hl : ∀ it ∈ l, it ∈ its) :
    readingLegs (r.program ++ more) (leafNaming nm r.freshKey n σ) l = (readingLegs r.program nm l).map σ :=
  readingLegs_leafNaming r.program more nm r.freshKey n σ l fun it hit =>
    item_node_key htb hit₀ (mem_allItems_entry hf hits (hl it hit))

/-- **The face holding a dart.** -/
theorem faceWith_eq (hnd : (r.faces.flatMap Prod.fst).Nodup) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) : r.faceWith i = f := by
  have h := filter_faces_eq Prod.fst r.faces f i hnd hf hi
  unfold Record.faceWith
  rw [← List.head?_filter, h]
  rfl

end SymPlGH.Paper.Section14Record
