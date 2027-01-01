module

public import SymPlGH.Paper.Section14RecordMoveWLPRunInvShape

/-!
# The vertex trees after the move at an unshaded doubled leaf, and the invariants of the trees and items

After the move of Lemma 14.11 on records (`wlpStep`) every tree of a vertex has a leaf or is a leg that ends nowhere
(`RTree.equality .nil`, proof of Lemma 14.23, `Trees`): the trees of the other vertices are those of the record, and the
new tree of the hub has the readout leaf of (B2), or the further legs of the old one with their leaves, or, when the
hub had no further leg, ends nowhere (`wlpStep_vertexLeaves`). With the invariants of the trees, the items and the
faces (`wlpStep_stageInv_trees`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {lk : LeafEmission} {r r' : Record} {d : ℕ} {K : RecordKit} {letters : List ℕ}
  {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt letters bank Gen}

/-- The new tree of the hub has a leaf or ends nowhere, when the further legs have a leaf or there are none. -/
theorem hubAfter_leaves_or (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) (hth : 0 < th.leaves ∨ th = .nil) :
    0 < (hubAfter ro th).leaves ∨ hubAfter ro th = .equality .nil := by
  rcases ro with _ | ⟨key, k, p⟩
  · rcases hth with hth | rfl
    · exact Or.inl (lt_of_lt_of_le hth (hubAfter_leaves_ge none th))
    · exact Or.inr rfl
  · left; cases th <;> simp [hubAfter, RTree.leaves, RForest.leaves]

/-- **Every tree of a vertex after the move has a leaf or ends nowhere**, when the further legs of the cleared tree
of the hub have a leaf or there are none. -/
theorem wlpStep_vertexLeaves (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r')
    (hth : ∀ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th) → 0 < th.leaves ∨ th = .nil) :
    ∀ v ∈ r'.vertexTrees, 0 < v.2.leaves ∨ v.2 = .equality .nil := by
  obtain ⟨U, cz, th, hs, -, hv, -⟩ := wlpStep_parts h
  intro v hvm
  rw [hv, Record.leafVertexTrees, List.mem_cons, List.mem_map] at hvm
  rcases hvm with rfl | ⟨w, hw, rfl⟩
  · exact hubAfter_leaves_or _ th (hth U cz th hs)
  · exact hI.vertexLeaves w (List.mem_of_mem_filter hw)

/-- **The invariants of the trees, the items and the faces after the move.** -/
theorem wlpStep_stageInv_trees (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hS : LeafShape r d)
    (hro : ∀ x, lk.readout r d = some x → x.2 < r'.program.length)
    (hth : ∀ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th) → 0 < th.leaves ∨ th = .nil) :
    (∀ t ∈ r'.trees, t.NodesBelow r'.program.length) ∧
      (∀ t ∈ r'.trees, t.ReadoutsFit r'.program) ∧ r'.ItemsKeyed ∧
      ((r'.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r'.stretches, s.1 < r'.graph.count) ∧
      ((r'.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r'.faces, ∀ i ∈ f.1, i < r'.graph.count) ∧
        ∀ f ∈ r'.faces, f.2.1.length = f.1.length) ∧
      (r'.rtrees.flatMap RTree.keys).Nodup ∧ r'.EntriesStart ∧
      (∀ it ∈ r'.allItems, it ∈ r'.rtrees.flatMap RTree.ritems) ∧
      (∀ v ∈ r'.vertexTrees, 0 < v.2.leaves ∨ v.2 = .equality .nil) ∧
      ∀ s ∈ r'.stretches, r'.graph.shaded.getD s.1 false = true := by
  obtain ⟨U, cz, th, hs, -⟩ := wlpStep_parts h
  have hF : LeafFaces r d U := leafU_eq hs ▸ hS.faces
  have hT := hS.trees
  exact ⟨wlpStep_treesBelow hI h hro, wlpStep_fit hI h,
    wlpStep_itemsKeyed hI h hT hs hF, wlpStep_stretchesKeyed h, wlpStep_facesNodup hI h hS.keep,
    wlpStep_keysNodup hI h hT.fromMap hT.dart hT.leafL hT.vertexKeys hT.leafTree hT.noStretch hT.keepBefore.1
      hT.keepBefore.2,
    wlpStep_entriesStart hI h hT hs hF hS.keep, wlpStep_itemsOfTrees hI h hT hs hF,
    wlpStep_vertexLeaves hI h hth, wlpStep_stretchesShaded h⟩

end SymPlGH.Paper.Section14Record
