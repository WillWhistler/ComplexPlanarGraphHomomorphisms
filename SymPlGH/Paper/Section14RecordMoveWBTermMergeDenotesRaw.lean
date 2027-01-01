module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeFacesOp
public import SymPlGH.Paper.Section14RecordMoveM2DenotesFields

/-!
# The unshaded bigon on records: the record of the merge describes the cleaned state after the merge (Theorem 14.10)

`mergeOp_denotesE`: the record after the merge (`Record.mergeOp`) describes the cleaned state after the merge of the
cleaned state that the record before the merge describes, with the darts numbered by rank: the darts, the vertex
records and fringes (`merge_denotes_base`), the faces (`mergeOp_faces_match`), the letters, the readout words, the
legs and the corners.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

mutual
/-- The readout leaves of a tree read nodes below a bound when the tree does. -/
theorem RTree.readout_below_mg {b : ℕ} : ∀ (t : RTree), t.NodesBelow b → ∀ o ∈ t.readoutLeaves, o.2.2.1 < b
  | .equality cs, h, o, ho => RForest.readout_below_mg cs h o ho
  | .crossing _ _ _ c, h, o, ho => RTree.readout_below_mg c h.2 o ho
  | .readout _ _ _ _, h, o, ho => by simp [RTree.readoutLeaves] at ho; subst ho; exact h
  | .corner _, _, o, ho => by simp [RTree.readoutLeaves] at ho

theorem RForest.readout_below_mg {b : ℕ} : ∀ (cs : RForest), cs.NodesBelow b → ∀ o ∈ cs.readoutLeaves, o.2.2.1 < b
  | .nil, _, o, ho => by simp [RForest.readoutLeaves] at ho
  | .cons t rest, h, o, ho => by
    simp only [RForest.readoutLeaves, List.mem_append] at ho
    rcases ho with ho | ho
    · exact RTree.readout_below_mg t h.1 o ho
    · exact RForest.readout_below_mg rest h.2 o ho
end

theorem RForest.readoutLeaves_collapseR_sub (cs : RForest) : ∀ o ∈ cs.collapseR.readoutLeaves, o ∈ cs.readoutLeaves := by
  intro o ho
  match cs with
  | .nil => simpa [RForest.collapseR, RTree.readoutLeaves] using ho
  | .cons t .nil => simpa [RForest.collapseR, RForest.readoutLeaves] using ho
  | .cons t (.cons u rest) => simpa [RForest.collapseR, RTree.readoutLeaves] using ho

/-- Dropping a chain keeps readout leaves of the tree. -/
theorem RTree.readoutLeaves_dropEq_sub (k : ℕ) (t : RTree) : ∀ o ∈ (t.dropEq k).readoutLeaves, o ∈ t.readoutLeaves := by
  intro o ho
  match t with
  | .equality (.cons a rest) =>
    simp only [RTree.dropEq] at ho
    split at ho
    · simp only [RTree.readoutLeaves, RForest.readoutLeaves, List.mem_append]
      exact Or.inr (RForest.readoutLeaves_collapseR_sub rest o ho)
    · exact ho
  | .equality .nil => simpa [RTree.dropEq, RTree.chainTo] using ho
  | .crossing κ p i c =>
    simp only [RTree.dropEq] at ho
    split at ho
    · simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
    · exact ho
  | .readout key k' p d =>
    simp only [RTree.dropEq] at ho
    split at ho
    · simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
    · exact ho
  | .corner c =>
    simp only [RTree.dropEq] at ho
    split at ho
    · simp [RTree.readoutLeaves, RForest.readoutLeaves] at ho
    · exact ho

theorem RTree.readoutLeaves_dropAt_sub (root : Bool) (k : ℕ) (t : RTree) :
    ∀ o ∈ (t.dropAt root k).readoutLeaves, o ∈ t.readoutLeaves := by
  intro o ho
  unfold RTree.dropAt at ho
  cases root
  · exact RTree.readoutLeaves_dropEq_sub k t o ho
  · simp only [ite_true] at ho
    match t, ho with
    | .crossing κ p i c, ho => exact RTree.readoutLeaves_dropEq_sub k c o ho
    | .equality cs, ho => exact RTree.readoutLeaves_dropEq_sub k _ o ho
    | .readout _ _ _ _, ho => exact RTree.readoutLeaves_dropEq_sub k _ o ho
    | .corner _, ho => exact RTree.readoutLeaves_dropEq_sub k _ o ho

end SymPlGH.Paper.Section14Record
