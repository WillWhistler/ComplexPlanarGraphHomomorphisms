module

public import SymPlGH.Paper.Section14RecordMoveSizeLeafPipe
public import SymPlGH.Paper.Section14RecordMoveWLPResidualShape

/-!
# The numbers of the subdivided record (proof of Lemma 14.23)

The subdivision of an edge by two vertices of degree two (`Record.subdivide`) adds two empty equality tensors to the
trees (`subdivide_trees`), four tokens of trees (`subdivide_treesCode`), and keeps the program, the expressions, the
forms and the number of faces. Its dart code has entries at most `Y + 4` when the old dart code has its entries and its
corner names at most `Y`, its darts at most `Y` and the new corner names are fresh (`subGraph_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem subdivide_trees (r : Record) (j c : ℕ) :
    ∀ t ∈ (r.subdivide j c).rtrees, t ∈ r.rtrees ∨ t = .equality .nil := by
  intro t ht
  simp only [Record.rtrees, Record.subdivide, List.map_append, List.map_cons, List.map_nil, List.flatMap_map,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with (ht | rfl | rfl) | ht
  · exact .inl (List.mem_append_left _ ht)
  · exact .inr rfl
  · exact .inr rfl
  · exact .inl (List.mem_append_right _ ht)

theorem subdivide_treesCode (r : Record) (j c : ℕ) :
    treesCode (r.subdivide j c).trees = treesCode r.trees + 4 := by
  simp only [treesCode, Record.trees, Record.subdivide, List.map_append, List.map_cons, List.map_nil,
    List.flatMap_map, List.sum_append, List.sum_cons, List.sum_nil]
  simp [RTree.code, RForest.code, RForest.length]
  omega

theorem subdivide_faces_length (r : Record) (j c : ℕ) : (r.subdivide j c).faces.length = r.faces.length := by
  simp [Record.subdivide]

theorem subFresh_le {r : Record} {Y : ℕ} (hn : ∀ x ∈ r.graph.cornerNames, x ≤ Y) : r.subFresh ≤ Y + 2 := by
  unfold Record.subFresh
  have := foldr_max_le hn
  simp only [SymPlGH.Decision.Even.Open.markOne, SymPlGH.Decision.Even.Open.markTwo]
  omega

/-- **The entries of the dart code after the subdivision.** -/
theorem subGraph_le {r : Record} {Y : ℕ} (hc : r.graph.count ≤ Y) (hl : ∀ x ∈ r.graph.left, x ≤ Y)
    (hr : ∀ x ∈ r.graph.right, x ≤ Y) (hn : ∀ x ∈ r.graph.cornerNames, x ≤ Y) {j c : ℕ} (hj : j ≤ Y)
    (hcY : c + 1 ≤ Y + 4) :
    (∀ x ∈ (r.subGraph j c).left, x ≤ Y + 4) ∧ (∀ x ∈ (r.subGraph j c).right, x ≤ Y + 4) ∧
      (∀ x ∈ (r.subGraph j c).cornerNames, x ≤ Y + 4) ∧ (r.subGraph j c).count ≤ Y + 4 := by
  have hL : ∀ i, r.graph.left.getD i 0 ≤ Y := getD_le_of_forall hl
  have hR : ∀ i, r.graph.right.getD i 0 ≤ Y := getD_le_of_forall hr
  have hN : ∀ i, r.graph.cornerNames.getD i 0 ≤ Y := getD_le_of_forall hn
  have hS : ∀ v, v ≤ Y → Record.subShift r.graph.count v ≤ Y + 4 := fun v hv => by
    unfold Record.subShift; split <;> omega
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, by simp [Record.subGraph]; omega⟩
  · simp only [Record.subGraph, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨i, -, rfl⟩ | rfl | rfl | rfl | rfl
    · exact hS _ (hL i)
    all_goals omega
  · simp only [Record.subGraph, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨i, -, rfl⟩ | rfl | rfl | rfl | rfl
    · split
      · omega
      · split
        · omega
        · exact hS _ (hR i)
    · omega
    · omega
    · omega
    · have := hR j; unfold Record.subB; omega
  · simp only [Record.subGraph, Record.subExt, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with ⟨i, -, rfl⟩ | rfl | rfl | rfl | rfl
    · exact (hN i).trans (by omega)
    all_goals omega

end SymPlGH.Paper.Section14Record
