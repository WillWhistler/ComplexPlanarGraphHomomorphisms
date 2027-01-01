module

public import SymPlGH.Paper.Section14RecordProgramOpsM2TokensRot
public import SymPlGH.Paper.Section14RecordProgramOpsM2TokensCoreMain
public import SymPlGH.Paper.Section14RecordMoveM2DenotesClose

/-!
# The letter of the cups of the contraction (proof of Lemma 14.23)

The letter at which the cups of the contraction are placed (`Record.m2Pos`) counts the letters of at most
`(D + 1) (3 I + 6 T + 4)` items, `D` the darts and `I` the items of the readings, `T` the nodes of the trees, each of
at most `2` to the power of the nodes of the program (`m2Pos_le_letters`). The rotation and the closing keep the trees and the
readings (`M2RotAgree.items_eq`, `M2RotAgree.faceDarts_eq`, `M2RotAgree.treeNodes_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

mutual
theorem ritems_length_le : ∀ t : RTree, t.ritems.length ≤ 2 * t.nodes
  | .equality cs => by have := ritems_forest_length_le cs; simp only [RTree.ritems, RTree.nodes]; omega
  | .crossing _ _ _ c => by
      have := ritems_length_le c; simp [RTree.ritems, RTree.nodes]; omega
  | .readout _ _ _ _ => by simp [RTree.ritems, RTree.nodes]
  | .corner _ => by simp [RTree.ritems, RTree.nodes]

theorem ritems_forest_length_le : ∀ cs : RForest, cs.ritems.length ≤ 2 * cs.nodes
  | .nil => by simp [RForest.ritems, RForest.nodes]
  | .cons t rest => by
      have := ritems_length_le t; have := ritems_forest_length_le rest
      simp only [RForest.ritems, RForest.nodes, List.length_append]; omega
end

namespace M2RotAgree

variable {r r₁ : Record} (hA : M2RotAgree r r₁)
include hA

theorem items_eq : r₁.items = r.items := by
  have := congrArg (List.map fun p : List ℕ × List (List RItem) => p.2.flatten.length) hA.faces
  simp only [List.map_map, Function.comp_def] at this
  unfold Record.items; exact congrArg List.sum this

theorem faceDarts_eq : r₁.faceDarts = r.faceDarts := by
  have := congrArg (List.map fun p : List ℕ × List (List RItem) => p.1.length) hA.faces
  simp only [List.map_map, Function.comp_def] at this
  unfold Record.faceDarts; exact congrArg List.sum this

theorem treeNodes_eq : r₁.treeNodes = r.treeNodes := by
  unfold Record.treeNodes; rw [hA.vertexTrees, hA.stretches]

end M2RotAgree

theorem itemLetters_le (ws : WordProgram) (l : List RItem) : itemLetters ws l ≤ l.length * 2 ^ ws.length := by
  unfold itemLetters
  calc (l.map fun it => (ws.word it.node).length).sum ≤ (l.map fun _ => 2 ^ ws.length).sum :=
        List.sum_le_sum fun it _ => by
          rw [SymPlGH.Record.Direct.CoreProg.word_length]; exact wordLens_le ws _
    _ = l.length * 2 ^ ws.length := by simp

theorem faceItems_length_le (r : Record) (f : M2Face) (hf : f ∈ r.faces ∨ f = ([], [], 0)) (j : ℕ) :
    (faceItems f j).length ≤ r.items := by
  unfold faceItems
  rcases hf with hf | rfl
  · rw [List.getD_eq_getElem?_getD]
    rcases e : f.2.1[f.1.idxOf j]? with _ | l
    · simp
    · simp only [Option.getD_some]
      have h1 : l.length ≤ f.2.1.flatten.length := by
        rw [List.length_flatten]; exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? e))
      have h2 : f.2.1.flatten.length ≤ r.items := by
        unfold Record.items
        exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun f : M2Face => f.2.1.flatten.length) hf)
      omega
  · simp

theorem m2Interval_items_le (r : Record) (z : ℕ) : (intervalItems (r.m2Interval z)).length ≤ 6 * r.treeNodes + 2 := by
  have h₁ := r.stretch_nodes_le (r.graph.R z)
  have h₂ := r.stretch_nodes_le (r.graph.L z)
  have h₃ := r.treeAt_nodes_le z
  have hl : ∀ fs : List (Bool × RTree), (intervalItems fs).length ≤ 2 * (fs.map fun f => f.2.nodes).sum := by
    intro fs
    induction fs with
    | nil => simp [intervalItems]
    | cons f fs ih =>
        have := ritems_length_le f.2
        simp only [intervalItems, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at ih ⊢
        omega
  unfold Record.m2Interval
  split_ifs <;> refine (hl _).trans ?_ <;>
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;>
    omega

theorem cupFace_mem_or_default (r : Record) (d : ℕ) : r.m2CupFace d ∈ r.faces ∨ r.m2CupFace d = ([], [], 0) := by
  unfold Record.m2CupFace
  rcases e : r.faces.find? (fun f => decide (r.m2Ra d ∈ f.1)) with _ | f
  · right; rw [e]; rfl
  · left; rw [e]; exact List.mem_of_find?_eq_some e

theorem m2CupE_length_le (r : Record) (d i : ℕ) : (r.m2CupE d i).length ≤ 3 * r.items + 6 * r.treeNodes + 4 := by
  have hf := cupFace_mem_or_default r d
  unfold Record.m2CupE
  refine (length_fuseSteps_le _ _).trans ?_
  refine (length_m2Entry_le _ _ _ _ _ _ _ _ _ _).trans ?_
  have h1 := faceItems_length_le r _ hf i
  have h2 := faceItems_length_le r _ hf (r.graph.L (r.graph.R (r.m2z d)))
  have h3 := faceItems_length_le r _ hf (r.graph.R (r.graph.L (r.m2z d)))
  have h4 := m2Interval_items_le r (r.m2z d)
  simp only [List.length_map]
  unfold Record.m2Fz
  omega

theorem cupFace_darts_le (r : Record) (d : ℕ) : (r.m2CupFace d).1.length ≤ r.faceDarts := by
  rcases cupFace_mem_or_default r d with hf | hf
  · unfold Record.faceDarts
    exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun f : M2Face => f.1.length) hf)
  · rw [hf]; simp

/-- **The letter of the cups is at most `(D + 1) (3 I + 6 T + 4)` letters of strings of the program.** -/
theorem m2Pos_le_letters (r : Record) (d : ℕ) :
    r.m2Pos d ≤ (r.faceDarts + 1) * (3 * r.items + 6 * r.treeNodes + 4) * 2 ^ (r.m2Nf d).2.1.1.length := by
  set ws := (r.m2Nf d).2.1.1
  set c := 3 * r.items + 6 * r.treeNodes + 4
  have hE := m2CupE_length_le r d
  unfold Record.m2Pos m2CupPos
  have h1 := itemLetters_le ws (((((r.m2CupFace d).1.filter (r.graph.m2Keep (r.m2z d))).drop
    (((r.m2CupFace d).1.filter (r.graph.m2Keep (r.m2z d))).idxOf (r.m2Ra d) + 1)).reverse.flatMap (r.m2CupE d)))
  have h2 := itemLetters_le ws ((r.m2CupE d (r.m2Ra d)).take (r.stretchItems (r.graph.R (r.m2Ra d))).length)
  have hl1 : ((((r.m2CupFace d).1.filter (r.graph.m2Keep (r.m2z d))).drop
      (((r.m2CupFace d).1.filter (r.graph.m2Keep (r.m2z d))).idxOf (r.m2Ra d) + 1)).reverse.flatMap
        (r.m2CupE d)).length ≤ r.faceDarts * c := by
    rw [List.length_flatMap]
    calc _ ≤ ((((r.m2CupFace d).1.filter (r.graph.m2Keep (r.m2z d))).drop
          (((r.m2CupFace d).1.filter (r.graph.m2Keep (r.m2z d))).idxOf (r.m2Ra d) + 1)).reverse.map fun _ => c).sum :=
          List.sum_le_sum fun i _ => hE i
      _ = (((r.m2CupFace d).1.filter (r.graph.m2Keep (r.m2z d))).drop
          (((r.m2CupFace d).1.filter (r.graph.m2Keep (r.m2z d))).idxOf (r.m2Ra d) + 1)).length * c := by simp
      _ ≤ r.faceDarts * c := by
          apply Nat.mul_le_mul_right
          have := cupFace_darts_le r d
          have := List.length_filter_le (r.graph.m2Keep (r.m2z d)) (r.m2CupFace d).1
          simp only [List.length_drop]; omega
  have hl2 : ((r.m2CupE d (r.m2Ra d)).take (r.stretchItems (r.graph.R (r.m2Ra d))).length).length ≤ c := by
    simp only [List.length_take]; exact (min_le_right _ _).trans (hE _)
  refine le_trans (Nat.add_le_add h1 h2) ?_
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ hl1) (Nat.mul_le_mul_right _ hl2)) ?_
  apply le_of_eq; ring

end SymPlGH.Paper.Section14Record
