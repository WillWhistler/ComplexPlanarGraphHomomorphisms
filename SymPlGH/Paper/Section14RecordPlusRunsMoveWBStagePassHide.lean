module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassForms
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassSwap
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageStart

/-!
# The pass of a deleted corner below a crossing: the corner leaf set apart (Theorem 14.10, `Clearing`; Lemma 14.23)

When a crossing lies directly above the corner leaf of `k`, the record `Record.passHidden` has the corner leaf of
`k` as the only leg of an equality tensor in its place (`RTree.cornerHidden`). The trees keep their keys, crossings,
readout leaves, items, corner leaves and leaves, so the record has the diagram of `r` and keeps the invariants
between the stages; no crossing lies directly above its corner leaf of `k`, and it is a place of the pass
(`passHidden_spot`). So the pass at `k` of `Record.passHidden` is a pass by a new crossing, and it keeps the
invariant of the expansion and the cover of the faces (`plusInvCover_passHidden`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The corner leaf `cn` as the only leg of an equality tensor.** -/
def RTree.cornerHidden (cn : ℕ) : RTree := .equality (.cons (.corner cn) .nil)

section Trees

variable (cn : ℕ)

mutual
theorem RTree.hidden_crossT : ∀ t : RTree, (RTree.substCorner cn (RTree.cornerHidden cn) t).crossT = t.crossT
  | .equality cs => by simp only [RTree.substCorner, RTree.crossT]; exact RForest.hidden_crossT cs
  | .crossing key p inv c => by simp only [RTree.substCorner, RTree.crossT]; rw [RTree.hidden_crossT c]
  | .readout _ _ _ _ => rfl
  | .corner c => by
    simp only [RTree.substCorner]; split
    · subst c; rfl
    · rfl
theorem RForest.hidden_crossT : ∀ cs : RForest, (RForest.substCorner cn (RTree.cornerHidden cn) cs).crossT = cs.crossT
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.crossT]; rw [RTree.hidden_crossT t, RForest.hidden_crossT rest]
end

mutual
theorem RTree.hidden_readoutsKND : ∀ t : RTree,
    (RTree.substCorner cn (RTree.cornerHidden cn) t).readoutsKND = t.readoutsKND
  | .equality cs => by simp only [RTree.substCorner, RTree.readoutsKND]; exact RForest.hidden_readoutsKND cs
  | .crossing key p inv c => by simp only [RTree.substCorner, RTree.readoutsKND]; exact RTree.hidden_readoutsKND c
  | .readout _ _ _ _ => rfl
  | .corner c => by
    simp only [RTree.substCorner]; split
    · subst c; rfl
    · rfl
theorem RForest.hidden_readoutsKND : ∀ cs : RForest,
    (RForest.substCorner cn (RTree.cornerHidden cn) cs).readoutsKND = cs.readoutsKND
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.readoutsKND]
    rw [RTree.hidden_readoutsKND t, RForest.hidden_readoutsKND rest]
end

mutual
theorem RTree.hidden_keys : ∀ t : RTree, (RTree.substCorner cn (RTree.cornerHidden cn) t).keys = t.keys
  | .equality cs => by simp only [RTree.substCorner, RTree.keys]; exact RForest.hidden_keys cs
  | .crossing key p inv c => by simp only [RTree.substCorner, RTree.keys]; rw [RTree.hidden_keys c]
  | .readout _ _ _ _ => rfl
  | .corner c => by
    simp only [RTree.substCorner]; split
    · subst c; rfl
    · rfl
theorem RForest.hidden_keys : ∀ cs : RForest, (RForest.substCorner cn (RTree.cornerHidden cn) cs).keys = cs.keys
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.keys]; rw [RTree.hidden_keys t, RForest.hidden_keys rest]
end

mutual
theorem RTree.hidden_crossingKeys : ∀ t : RTree,
    (RTree.substCorner cn (RTree.cornerHidden cn) t).crossingKeys = t.crossingKeys
  | .equality cs => by simp only [RTree.substCorner, RTree.crossingKeys]; exact RForest.hidden_crossingKeys cs
  | .crossing key p inv c => by simp only [RTree.substCorner, RTree.crossingKeys]; rw [RTree.hidden_crossingKeys c]
  | .readout _ _ _ _ => rfl
  | .corner c => by
    simp only [RTree.substCorner]; split
    · subst c; rfl
    · rfl
theorem RForest.hidden_crossingKeys : ∀ cs : RForest,
    (RForest.substCorner cn (RTree.cornerHidden cn) cs).crossingKeys = cs.crossingKeys
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.crossingKeys]
    rw [RTree.hidden_crossingKeys t, RForest.hidden_crossingKeys rest]
end

mutual
theorem RTree.hidden_readoutKeys : ∀ t : RTree,
    (RTree.substCorner cn (RTree.cornerHidden cn) t).readoutKeys = t.readoutKeys
  | .equality cs => by simp only [RTree.substCorner, RTree.readoutKeys]; exact RForest.hidden_readoutKeys cs
  | .crossing key p inv c => by simp only [RTree.substCorner, RTree.readoutKeys]; exact RTree.hidden_readoutKeys c
  | .readout _ _ _ _ => rfl
  | .corner c => by
    simp only [RTree.substCorner]; split
    · subst c; rfl
    · rfl
theorem RForest.hidden_readoutKeys : ∀ cs : RForest,
    (RForest.substCorner cn (RTree.cornerHidden cn) cs).readoutKeys = cs.readoutKeys
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.readoutKeys]
    rw [RTree.hidden_readoutKeys t, RForest.hidden_readoutKeys rest]
end

mutual
theorem RTree.hidden_ritems : ∀ t : RTree, (RTree.substCorner cn (RTree.cornerHidden cn) t).ritems = t.ritems
  | .equality cs => by simp only [RTree.substCorner, RTree.ritems]; exact RForest.hidden_ritems cs
  | .crossing key p inv c => by simp only [RTree.substCorner, RTree.ritems]; rw [RTree.hidden_ritems c]
  | .readout _ _ _ _ => rfl
  | .corner c => by
    simp only [RTree.substCorner]; split
    · subst c; rfl
    · rfl
theorem RForest.hidden_ritems : ∀ cs : RForest, (RForest.substCorner cn (RTree.cornerHidden cn) cs).ritems = cs.ritems
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.ritems]; rw [RTree.hidden_ritems t, RForest.hidden_ritems rest]
end

mutual
theorem RTree.hidden_cornerNames : ∀ t : RTree,
    (RTree.substCorner cn (RTree.cornerHidden cn) t).cornerNames = t.cornerNames
  | .equality cs => by simp only [RTree.substCorner, RTree.cornerNames]; exact RForest.hidden_cornerNames cs
  | .crossing key p inv c => by simp only [RTree.substCorner, RTree.cornerNames]; exact RTree.hidden_cornerNames c
  | .readout _ _ _ _ => rfl
  | .corner c => by
    simp only [RTree.substCorner]; split
    · subst c; rfl
    · rfl
theorem RForest.hidden_cornerNames : ∀ cs : RForest,
    (RForest.substCorner cn (RTree.cornerHidden cn) cs).cornerNames = cs.cornerNames
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.cornerNames]
    rw [RTree.hidden_cornerNames t, RForest.hidden_cornerNames rest]
end

mutual
theorem RTree.hidden_leaves : ∀ t : RTree, (RTree.substCorner cn (RTree.cornerHidden cn) t).leaves = t.leaves
  | .equality cs => by simp only [RTree.substCorner, RTree.leaves]; exact RForest.hidden_leaves cs
  | .crossing key p inv c => by simp only [RTree.substCorner, RTree.leaves]; exact RTree.hidden_leaves c
  | .readout _ _ _ _ => rfl
  | .corner c => by
    simp only [RTree.substCorner]; split
    · subst c; rfl
    · rfl
theorem RForest.hidden_leaves : ∀ cs : RForest, (RForest.substCorner cn (RTree.cornerHidden cn) cs).leaves = cs.leaves
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.leaves]; rw [RTree.hidden_leaves t, RForest.hidden_leaves rest]
end

mutual
theorem RTree.hidden_nodesBelow (b : ℕ) : ∀ t : RTree,
    (RTree.substCorner cn (RTree.cornerHidden cn) t).NodesBelow b ↔ t.NodesBelow b
  | .equality cs => by simp only [RTree.substCorner, RTree.NodesBelow]; exact RForest.hidden_nodesBelow b cs
  | .crossing key p inv c => by
    simp only [RTree.substCorner, RTree.NodesBelow]; rw [RTree.hidden_nodesBelow b c]
  | .readout _ _ _ _ => Iff.rfl
  | .corner c => by
    simp only [RTree.substCorner]; split
    · subst c; simp [RTree.cornerHidden, RTree.NodesBelow, RForest.NodesBelow]
    · exact Iff.rfl
theorem RForest.hidden_nodesBelow (b : ℕ) : ∀ cs : RForest,
    (RForest.substCorner cn (RTree.cornerHidden cn) cs).NodesBelow b ↔ cs.NodesBelow b
  | .nil => Iff.rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.NodesBelow]
    rw [RTree.hidden_nodesBelow b t, RForest.hidden_nodesBelow b rest]
end

mutual
theorem RTree.hidden_fit (ws : WordProgram) : ∀ t : RTree,
    (RTree.substCorner cn (RTree.cornerHidden cn) t).ReadoutsFit ws ↔ t.ReadoutsFit ws
  | .equality cs => by simp only [RTree.substCorner, RTree.ReadoutsFit]; exact RForest.hidden_fit ws cs
  | .crossing key p inv c => by simp only [RTree.substCorner, RTree.ReadoutsFit]; exact RTree.hidden_fit ws c
  | .readout _ _ _ _ => Iff.rfl
  | .corner c => by
    simp only [RTree.substCorner]; split
    · subst c; simp [RTree.cornerHidden, RTree.ReadoutsFit, RTree.ReadoutsFit.RForest.ReadoutsFit]
    · exact Iff.rfl
theorem RForest.hidden_fit (ws : WordProgram) : ∀ cs : RForest,
    RTree.ReadoutsFit.RForest.ReadoutsFit ws (RForest.substCorner cn (RTree.cornerHidden cn) cs) ↔
      RTree.ReadoutsFit.RForest.ReadoutsFit ws cs
  | .nil => Iff.rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RTree.ReadoutsFit.RForest.ReadoutsFit]
    rw [RTree.hidden_fit ws t, RForest.hidden_fit ws rest]
end

theorem RTree.isCornerOf_hidden (t : RTree) : (RTree.substCorner cn (RTree.cornerHidden cn) t).isCornerOf cn = false := by
  cases t with
  | corner c =>
    simp only [RTree.substCorner]; split
    · rfl
    · next h => simp [RTree.isCornerOf, h]
  | _ => rfl

mutual
theorem RTree.hidden_cornerCrossing : ∀ t : RTree,
    (RTree.substCorner cn (RTree.cornerHidden cn) t).cornerCrossing cn = none
  | .equality cs => by simp only [RTree.substCorner, RTree.cornerCrossing]; exact RForest.hidden_cornerCrossing cs
  | .crossing key p inv c => by
    simp only [RTree.substCorner, RTree.cornerCrossing, RTree.isCornerOf_hidden, Bool.false_eq_true, ite_false]
    exact RTree.hidden_cornerCrossing c
  | .readout _ _ _ _ => rfl
  | .corner c => by
    simp only [RTree.substCorner]; split
    · simp [RTree.cornerHidden, RTree.cornerCrossing, RForest.cornerCrossing]
    · rfl
theorem RForest.hidden_cornerCrossing : ∀ cs : RForest,
    (RForest.substCorner cn (RTree.cornerHidden cn) cs).cornerCrossing cn = none
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.cornerCrossing]
    rw [RTree.hidden_cornerCrossing t, RForest.hidden_cornerCrossing rest]; rfl
end

theorem RTree.hidden_crossingsKN (t : RTree) :
    (RTree.substCorner cn (RTree.cornerHidden cn) t).crossingsKN = t.crossingsKN := by
  rw [← RTree.crossT_kn, ← RTree.crossT_kn, RTree.hidden_crossT]

theorem RTree.hidden_crossingsKI (t : RTree) :
    (RTree.substCorner cn (RTree.cornerHidden cn) t).crossingsKI = t.crossingsKI := by
  rw [← RTree.crossT_ki, ← RTree.crossT_ki, RTree.hidden_crossT]

mutual
theorem RTree.hidden_invOf (κ : ℕ) : ∀ t : RTree, (RTree.substCorner cn (RTree.cornerHidden cn) t).invOf κ = t.invOf κ
  | .equality cs => by simp only [RTree.substCorner, RTree.invOf]; exact RForest.hidden_invOf κ cs
  | .crossing key p inv c => by simp only [RTree.substCorner, RTree.invOf]; rw [RTree.hidden_invOf κ c]
  | .readout _ _ _ _ => rfl
  | .corner c => by
    simp only [RTree.substCorner]; split
    · subst c; rfl
    · rfl
theorem RForest.hidden_invOf (κ : ℕ) : ∀ cs : RForest,
    (RForest.substCorner cn (RTree.cornerHidden cn) cs).invOf κ = cs.invOf κ
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.substCorner, RForest.invOf]; rw [RTree.hidden_invOf κ t, RForest.hidden_invOf κ rest]
end

end Trees

/-! ## The record with the corner leaf set apart -/

/-- **The record with the corner leaf of `k` set apart** as the only leg of an equality tensor. -/
def Record.passHidden (r : Record) (k : ℕ) : Record :=
  { r with vertexTrees := r.vertexTrees.map fun v => (v.1, RTree.substCorner (r.passCn k) (RTree.cornerHidden (r.passCn k)) v.2) }

section Hidden

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record}
  {k : ℕ}

theorem passHidden_trees : (r.passHidden k).trees =
    (r.vertexTrees.map Prod.snd).map (RTree.substCorner (r.passCn k) (RTree.cornerHidden (r.passCn k))) ++
      r.stretchTrees := by
  simp [Record.passHidden, Record.trees_split, Record.stretchTrees]

theorem passHidden_flatMap {β : Type} (g : RTree → List β)
    (hg : ∀ t, g (RTree.substCorner (r.passCn k) (RTree.cornerHidden (r.passCn k)) t) = g t) :
    (r.passHidden k).trees.flatMap g = r.trees.flatMap g := by
  rw [passHidden_trees, Record.trees_split, List.flatMap_append, List.flatMap_append, List.flatMap_map]
  simp only [hg]

theorem passHidden_crossingItems : Record.crossingItems (r.passHidden k) = Record.crossingItems r :=
  passHidden_flatMap _ (RTree.hidden_crossingsKN _)

theorem passHidden_crossingInvs : Record.crossingInvs (r.passHidden k) = Record.crossingInvs r :=
  passHidden_flatMap _ (RTree.hidden_crossingsKI _)

theorem passHidden_readoutItems : Record.readoutItems (r.passHidden k) = Record.readoutItems r :=
  passHidden_flatMap _ (RTree.hidden_readoutsKND _)

theorem passHidden_crossT : (r.passHidden k).trees.flatMap RTree.crossT = r.trees.flatMap RTree.crossT :=
  passHidden_flatMap _ (RTree.hidden_crossT _)

theorem passHidden_rtreeKeys : (r.passHidden k).rtrees.flatMap RTree.keys = r.rtrees.flatMap RTree.keys :=
  passHidden_flatMap _ (RTree.hidden_keys _)

theorem passHidden_ritems : (r.passHidden k).rtrees.flatMap RTree.ritems = r.rtrees.flatMap RTree.ritems :=
  passHidden_flatMap _ (RTree.hidden_ritems _)

theorem passHidden_allItems : (r.passHidden k).allItems = r.allItems := rfl

theorem passHidden_keyBound : (r.passHidden k).keyBound = r.keyBound := by
  unfold Record.keyBound Record.usedKeys
  rw [passHidden_rtreeKeys]; rfl

theorem passHidden_passCn : (r.passHidden k).passCn k = r.passCn k := rfl

theorem passHidden_passFound : (r.passHidden k).passFound k = none := by
  unfold Record.passFound
  rw [passHidden_passCn]
  simp only [Record.passHidden, List.map_map, Function.comp_def, RTree.hidden_cornerCrossing]
  induction r.vertexTrees with
  | nil => rfl
  | cons v l ih => simpa [List.findSome?] using ih

theorem passHidden_passFz : (r.passHidden k).passFz k = r.passFz k := rfl
theorem passHidden_passWy : (r.passHidden k).passWy k = r.passWy k := rfl

theorem passHidden_passPc :
    (r.passHidden k).passPc k = ((r.passWy k).1, r.keyBound, (r.passWy k).2, true) := by
  unfold Record.passPc
  rw [passHidden_passFound, passHidden_keyBound]; rfl

theorem passHidden_passFresh : (r.passHidden k).passFresh k = true := by
  unfold Record.passFresh; rw [passHidden_passPc]

theorem passHidden_passKey : (r.passHidden k).passKey k = r.keyBound := by
  unfold Record.passKey; rw [passHidden_passPc]

theorem passHidden_passNode : (r.passHidden k).passNode k = (r.passWy k).2 := by
  unfold Record.passNode; rw [passHidden_passPc]

theorem passHidden_passWs : (r.passHidden k).passWs k = (r.passWy k).1 := by
  unfold Record.passWs; rw [passHidden_passPc]

theorem passHidden_itemWord : (r.passHidden k).itemWord = r.itemWord := by
  funext it
  unfold Record.itemWord
  have e : (r.passHidden k).rtrees.map (RTree.invOf it.key) = r.rtrees.map (RTree.invOf it.key) := by
    simp [Record.passHidden, Record.rtrees, List.map_map, Function.comp_def, RTree.hidden_invOf]
  rw [e]; rfl

/-- **The record with the corner leaf set apart keeps the invariants between the stages.** -/
theorem passHidden_stageInv (hS : StageInv K letters r) : StageInv K letters (r.passHidden k) :=
  { hS with
    treesBelow := fun t ht => by
      rw [passHidden_trees, List.mem_append] at ht
      rcases ht with ht | ht
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact (RTree.hidden_nodesBelow _ _ u).mpr (hS.treesBelow u (List.mem_append_left _ hu))
      · exact hS.treesBelow t (List.mem_append_right _ ht)
    fit := fun t ht => by
      rw [passHidden_trees, List.mem_append] at ht
      rcases ht with ht | ht
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact (RTree.hidden_fit _ _ u).mpr (hS.fit u (List.mem_append_left _ hu))
      · exact hS.fit t (List.mem_append_right _ ht)
    keyed := by
      have hc : (r.passHidden k).crossingKeys = r.crossingKeys := passHidden_flatMap _ (RTree.hidden_crossingKeys _)
      have hr : (r.passHidden k).readoutKeys = r.readoutKeys := passHidden_flatMap _ (RTree.hidden_readoutKeys _)
      unfold Record.ItemsKeyed
      rw [hc, hr, passHidden_allItems]
      exact hS.keyed
    keysNodup := by rw [passHidden_rtreeKeys]; exact hS.keysNodup
    itemsOfTrees := fun it hit => by rw [passHidden_ritems]; exact hS.itemsOfTrees it hit
    vertexLeaves := fun v hv => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      rcases hS.vertexLeaves u hu with h | h
      · exact .inl (by rw [RTree.hidden_leaves]; exact h)
      · exact .inr (by rw [h]; rfl)
    contentLetters := by
      intro f hf
      rw [show nodeValue K (r.passHidden k) = nodeValue K r from rfl, passHidden_itemWord]
      exact hS.contentLetters f hf
    contentWord := by
      intro f hf
      rw [show nodeValue K (r.passHidden k) = nodeValue K r from rfl, passHidden_itemWord]
      exact hS.contentWord f hf
    belowSep := by
      unfold Record.BelowSep
      rw [below_congr_e (r' := r.passHidden k) (r := r) rfl]
      exact hS.belowSep }

theorem passHidden_formsSoundOff {c : ℕ} (hF : r.FormsSoundOff K Kt c) : (r.passHidden k).FormsSoundOff K Kt c := hF

/-- **The record with the corner leaf set apart is a place of the pass**, when the corner leaf of `k` occurs once. -/
theorem passHidden_spot (hs : PassSpot r k)
    (hcn : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) = 1) :
    PassSpot (r.passHidden k) k :=
  { hs with
    corner_once := fun _ => by
      show (((r.vertexTrees.map fun v => (v.1, _)).map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) = 1
      have e : ∀ l : List (ℕ × RTree), ((l.map fun v => (v.1, RTree.substCorner (r.passCn k)
          (RTree.cornerHidden (r.passCn k)) v.2)).map Prod.snd).flatMap RTree.cornerNames =
          (l.map Prod.snd).flatMap RTree.cornerNames := by
        intro l; induction l with
        | nil => rfl
        | cons v l ih => simp only [List.map_cons, List.flatMap_cons, RTree.hidden_cornerNames, ih]
      rw [e]; exact hcn
    near := fun κ p inv h => by rw [passHidden_passFound] at h; cases h
    far := fun κ p inv h => by rw [passHidden_passFound] at h; cases h }

/-- The record with the corner leaf set apart has the shared leaves of `r`. -/
theorem passHidden_shared (q : ℕ) : Record.SharedLeaf K (r.passHidden k) q ↔ Record.SharedLeaf K r q := by
  unfold Record.SharedLeaf Record.itemNodes
  rw [passHidden_crossingItems, passHidden_readoutItems, passHidden_allItems]; rfl

/-- **The record with the corner leaf set apart has the diagram of `r`.** -/
theorem passHidden_plusInvCover (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    PlusInv Cat K (r.passHidden k) ∧ FaceCover Cat K (r.passHidden k) := by
  have hsh : ∀ q, Record.SharedLeaf K (r.passHidden k) q ↔ Record.SharedLeaf K r q := by
    intro q
    unfold Record.SharedLeaf Record.itemNodes
    rw [passHidden_crossingItems, passHidden_readoutItems, passHidden_allItems]; rfl
  have SD : Record.SameDiagramM Cat K r (r.passHidden k) :=
    { program := rfl
      len := rfl
      tag := fun _ => rfl
      slots := fun _ => rfl
      crossings := fun κ p => by rw [passHidden_crossingItems]
      readouts := fun κ p d => by rw [passHidden_readoutItems]
      sideDualEq := by funext κ c; unfold Record.sideDual; rw [passHidden_crossingInvs]
      leaf := fun _ _ _ _ => rfl
      starts := fun _ _ _ _ => rfl
      aux := fun _ _ _ _ => rfl
      shared := fun q h => (hsh q).mp h }
  refine ⟨⟨SD.plusRunInvWM hP.1.runs, hP.1.covered, ?_⟩, SD.faceCoverM (fun _ => rfl) hP.2⟩
  exact formsRun_of_eq (r := r) (r' := r.passHidden k) rfl rfl rfl (fun _ => rfl) rfl hsh hP.1.forms

end Hidden

end SymPlGH.Paper.Section14Record
