module

public import SymPlGH.Paper.Section14RecordMoveWBClearWrapPass
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvCounts
public import SymPlGH.Paper.Section14RecordMoveShadedTally
public import SymPlGH.Paper.Section14RecordPlusReadoutsSplit
public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesRest

/-!
# The program written by a pass, counted by items (proof of Lemma 14.23)

The pass of a deleted corner writes at most two program nodes for each piece of its interval and two more, the crossings
charged three each (`passRec_potential`). The wrapped pass writes in addition the node for the dual of the string of
the items read first in the face beyond those moved by the pass, at most two for each such item and two
(`frontDual_length_le`). The items moved are read first in that face, so together the wrapped pass writes at most two
for each item read first and four (`wrapPassRec_potential_items`). The items read first in a face, and the items of the
hanging trees of a stretch, are at most two for each crossing and one for each readout leaf of the trees
(`relistFront_length_le`, `passMoved_length_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {k : ℕ}

theorem dualCount_le_length (ps : List (ℕ × Bool)) : dualCount ps ≤ ps.length :=
  List.length_filter_le _ _

/-- **The pieces of the interval of a pass are as many as the items it moves.** -/
theorem passMoved_length_eq : (r.passMoved k).length = (intervalPieces (r.passFz k)).length := by
  have := congrArg List.length (passMoved_nodes (r := r) (k := k))
  simpa using this

/-- **The items read first in a face listed from its `j`-th dart are at most the items of the faces.** -/
theorem relistFront_length_le_items {fi : ℕ} (hfi : fi < r.faces.length) (j : ℕ) :
    (r.relistFront fi j).length ≤ r.items := by
  have h₁ : (r.relistFront fi j).length ≤ (r.faceGet fi).2.1.flatten.length := by
    unfold Record.relistFront
    rw [List.length_flatten, List.length_flatten, List.map_reverse, List.sum_reverse]
    conv_rhs => rw [← List.take_append_drop j (r.faceGet fi).2.1]
    rw [List.map_append, List.sum_append]
    omega
  have h₂ : (r.faceGet fi).2.1.flatten.length ≤ r.items := by
    unfold Record.items
    exact List.le_sum_of_mem (List.mem_map_of_mem (faceGet_mem hfi))
  omega

/-- **The items read first in a face are at most two for each crossing and one for each readout leaf.** -/
theorem relistFront_length_le {fi : ℕ} (hS : StageInv K letters r) (hfi : fi < r.faces.length) (j : ℕ) :
    (r.relistFront fi j).length ≤ 2 * r.treeCrossings + r.treeReadouts :=
  (relistFront_length_le_items hfi j).trans (Record.items_le r hS.keyed)

/-- The items of an entry of a face are at most the items of the faces. -/
theorem faceItems_length_le_items {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (i : ℕ) :
    (faceItems f i).length ≤ r.items := by
  have h₁ : (faceItems f i).length ≤ f.2.1.flatten.length := by
    unfold faceItems
    rw [List.length_flatten]
    cases h : f.2.1[f.1.idxOf i]? with
    | none => simp [List.getD_eq_getElem?_getD, h]
    | some l =>
      simp only [List.getD_eq_getElem?_getD, h, Option.getD_some]
      exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? h))
  have h₂ : f.2.1.flatten.length ≤ r.items := by
    unfold Record.items
    exact List.le_sum_of_mem (List.mem_map_of_mem hf)
  omega

/-- **The items moved by a pass are at most two for each crossing and one for each readout leaf**: they are read
first in the entry of `a`. -/
theorem passMoved_length_le (hS : StageInv K letters r) (hs : PassSpot r k) :
    (r.passMoved k).length ≤ 2 * r.treeCrossings + r.treeReadouts := by
  obtain ⟨f, hf, pre, post, hfl⟩ := hs.face_a
  have ha : r.passA k ∈ f.1 := by rw [hfl]; simp
  obtain ⟨t, ht⟩ := stretch_prefix hS hf ha
  rw [passR_a hs, stretchItems_lk] at ht
  have h₁ : (r.passMoved k).length ≤ (faceItems f (r.passA k)).length := by
    rw [← ht, List.length_append]; omega
  exact h₁.trans ((faceItems_length_le_items hf _).trans (Record.items_le r hS.keyed))

/-- **The plain pass writes at most two program nodes for each item it moves and two**, the crossings charged three
each. -/
theorem passRec_potential_items (hS : StageInv K letters r) (hs : PassSpot r k) :
    (r.passRec k).programNodes + 3 * (r.passRec k).treeCrossings ≤
      r.programNodes + 3 * r.treeCrossings + (2 * (2 * r.treeCrossings + r.treeReadouts) + 2) := by
  have h₁ := passRec_potential hS hs
  have h₂ := passMoved_length_le hS hs
  have h₃ := passMoved_length_eq (r := r) (k := k)
  have h₄ := dualCount_le_length (intervalPieces (r.passFz k))
  omega

/-- **The cost of a step of the passes**: the dart code, the exponent, the leaves, the corner and readout leaves
and the roots of the vertex trees are kept, at most one crossing is added and none removed, and the program, the
crossings charged three each, and the expressions grow by at most two for each two crossings and readout leaf, and
four and five more. -/
def Record.PassCost (r r' : Record) : Prop :=
  r'.graph = r.graph ∧ r'.q = r.q ∧ r'.treeLeaves = r.treeLeaves ∧ r'.treeCorners = r.treeCorners ∧
    r'.treeReadouts = r.treeReadouts ∧ r'.vertexTrees.map Prod.fst = r.vertexTrees.map Prod.fst ∧
    r.treeCrossings ≤ r'.treeCrossings ∧ r'.treeCrossings ≤ r.treeCrossings + 1 ∧
    r'.programNodes + 3 * r'.treeCrossings ≤
      r.programNodes + 3 * r.treeCrossings + (2 * (2 * r.treeCrossings + r.treeReadouts) + 4) ∧
    r'.exprNodes ≤ r.exprNodes + (2 * (2 * r.treeCrossings + r.treeReadouts) + 5) ∧
    (r.ReadoutsSplit → r'.ReadoutsSplit)

theorem Record.passCost_refl (r : Record) : r.PassCost r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, le_rfl, by omega, by omega, by omega, id⟩

/-- **The plain pass keeps the readout leaves split**: its trees carry the readout leaves of the old ones, on a longer
program. -/
theorem passRec_readoutsSplit (hS : StageInv K letters r) (hs : PassSpot r k) (h : r.ReadoutsSplit) :
    (r.passRec k).ReadoutsSplit := by
  obtain ⟨⟨more, hmore⟩, -⟩ := passWs_facts hS hs
  refine Record.readoutsSplit_of_leaves h ⟨more, by rw [passRec_program hs.fz_ne]; exact hmore⟩ ?_
  intro t ht o ho
  have ht' := (passRec_trees_perm hS hs).subset ht
  rcases List.mem_append.mp ht' with h1 | h1
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
    refine ⟨u, List.mem_append_left _ hu, ?_⟩
    unfold Record.passTree at ho
    split at ho
    · rwa [RTree.substCorner_readoutLeaves] at ho
    · rwa [RTree.setNode_readoutLeaves] at ho
  · exact ⟨t, List.mem_append_right _ h1, ho⟩

/-- **The cost of the plain pass.** -/
theorem passRec_cost (hS : StageInv K letters r) (hs : PassSpot r k) : r.PassCost (r.passRec k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8⟩ := passRec_counts_spec hS (fun _ => hs)
  obtain ⟨-, -, -, hc, -⟩ := passRec_counts hS hs
  have hp := passRec_potential_items hS hs
  have hm := passMoved_length_le hS hs
  have hm' := passMoved_length_eq (r := r) (k := k)
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, by omega, ?_, passRec_readoutsSplit hS hs⟩
  · rw [hc]; omega
  · rw [hc]; split <;> omega
  · rw [h8]; omega

section Spec

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The program of the wrapped pass, counted by items**: the program with three for each crossing grows by at most
the pieces of the interval and their duals and two, and two for each item read first in the face beyond those moved,
and two. -/
theorem wrapPassRec_potential (hS : StageInv K letters r) (hK : K.DetachedLocal) {fi : ℕ}
    (hfi : fi < r.faces.length) {mid : List ℕ} (hwrap : (r.faceGet fi).1 = r.passB k :: mid ++ [r.passA k])
    (hs₁ : PassSpot (r.relistPlain fi (r.wrapJ fi)) k) :
    (r.wrapPassRec k fi ops).programNodes + 3 * (r.wrapPassRec k fi ops).treeCrossings ≤
      r.programNodes + 3 * r.treeCrossings +
        ((intervalPieces (r.passFz k)).length + dualCount (intervalPieces (r.passFz k)) + 2) +
          (2 * (r.wrapXs k fi).length + 2) := by
  obtain ⟨-, -, hj⟩ := wrap_front hS hfi hwrap r.exprs.length
  have hS₁ := relistPlain_stageInv hS hK hfi hj
  have h7 := passRec_potential hS₁ hs₁
  have hl := frontDual_length_le (r.wrapMid k fi).program (r.passWy k).2 (r.wrapXs k fi)
  have hpush : ((r.wrapMid k fi).pushWords ((r.wrapFd k fi).1.drop (r.wrapMid k fi).program.length)).program.length
      ≤ (r.wrapMid k fi).program.length + 2 * (r.wrapXs k fi).length + 2 := by
    simp only [Record.pushWords, List.length_append, List.length_drop]
    have : (r.wrapFd k fi).1.length ≤ (r.wrapMid k fi).program.length + 2 * (r.wrapXs k fi).length + 2 := hl
    omega
  have hpW : (r.wrapPassRec k fi ops).program =
      ((r.wrapMid k fi).pushWords ((r.wrapFd k fi).1.drop (r.wrapMid k fi).program.length)).program := rfl
  have hc : (r.wrapPassRec k fi ops).treeCrossings =
      ((r.relistPlain fi (r.wrapJ fi)).passRec k).treeCrossings := rfl
  have hc₁ : (r.relistPlain fi (r.wrapJ fi)).treeCrossings = r.treeCrossings := rfl
  have hp₁ : (r.relistPlain fi (r.wrapJ fi)).programNodes = r.programNodes := rfl
  have hfz : (r.relistPlain fi (r.wrapJ fi)).passFz k = r.passFz k := rfl
  have hpw : (r.wrapPassRec k fi ops).program.length ≤
      ((r.relistPlain fi (r.wrapJ fi)).passRec k).program.length + 2 * (r.wrapXs k fi).length + 2 := by
    rw [hpW]; exact hpush
  rw [hc₁, hp₁, hfz] at h7
  unfold Record.programNodes at h7 ⊢
  rw [hc]
  omega

/-- **The dual pieces of the wrapped pass are the items read first beyond those moved.** -/
theorem wrapXs_length (fi : ℕ) :
    (r.wrapXs k fi).length = (r.relistFront fi (r.wrapJ fi)).length - (r.passMoved k).length := by
  simp [Record.wrapXs, wlpDualPairs]

/-- **The items moved by the wrapped pass are read first in the face.** -/
theorem passMoved_le_front (hS : StageInv K letters r) (hK : K.DetachedLocal) {fi : ℕ}
    (hfi : fi < r.faces.length) {mid : List ℕ} (hwrap : (r.faceGet fi).1 = r.passB k :: mid ++ [r.passA k])
    (hs₁ : PassSpot (r.relistPlain fi (r.wrapJ fi)) k) :
    (r.passMoved k).length ≤ (r.relistFront fi (r.wrapJ fi)).length := by
  obtain ⟨hf1, hfront, hj⟩ := wrap_front hS hfi hwrap r.exprs.length
  have hS₁ := relistPlain_stageInv hS hK hfi hj
  have hmem₁ : r.relistFace fi (r.wrapJ fi) r.exprs.length ∈ (r.relistPlain fi (r.wrapJ fi)).faces := by
    rw [relistPlain_faces]
    exact List.mem_iff_getElem.mpr ⟨fi, by simpa using hfi, by simp⟩
  have hpre := stretch_prefix hS₁ hmem₁ (show (r.relistPlain fi (r.wrapJ fi)).passA k ∈
    (r.relistFace fi (r.wrapJ fi) r.exprs.length).1 by rw [hf1]; exact List.mem_cons_self)
  rw [passR_a hs₁, stretchItems_lk] at hpre
  change r.passMoved k <+: faceItems (r.relistFace fi (r.wrapJ fi) r.exprs.length) (r.passA k) at hpre
  rw [← hfront] at hpre
  exact hpre.length_le

/-- **The wrapped pass writes at most two program nodes for each item read first in the face, and four**, the
crossings charged three each. -/
theorem wrapPassRec_potential_items (hS : StageInv K letters r) (hK : K.DetachedLocal) {fi : ℕ}
    (hfi : fi < r.faces.length) {mid : List ℕ} (hwrap : (r.faceGet fi).1 = r.passB k :: mid ++ [r.passA k])
    (hs₁ : PassSpot (r.relistPlain fi (r.wrapJ fi)) k) :
    (r.wrapPassRec k fi ops).programNodes + 3 * (r.wrapPassRec k fi ops).treeCrossings ≤
      r.programNodes + 3 * r.treeCrossings + (2 * (2 * r.treeCrossings + r.treeReadouts) + 4) := by
  have h₁ := wrapPassRec_potential ops hS hK hfi hwrap hs₁
  have h₂ := wrapXs_length (r := r) (k := k) fi
  have h₃ := passMoved_le_front hS hK hfi hwrap hs₁
  have h₄ := relistFront_length_le hS hfi (r.wrapJ fi)
  have h₅ := passMoved_length_eq (r := r) (k := k)
  have h₆ := dualCount_le_length (intervalPieces (r.passFz k))
  omega

/-- **The cost of the wrapped pass.** -/
theorem wrapPassRec_cost (hS : StageInv K letters r) (hK : K.DetachedLocal) {fi : ℕ}
    (hfi : fi < r.faces.length) {mid : List ℕ} (hwrap : (r.faceGet fi).1 = r.passB k :: mid ++ [r.passA k])
    (hs₁ : PassSpot (r.relistPlain fi (r.wrapJ fi)) k) : r.PassCost (r.wrapPassRec k fi ops) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8⟩ := wrapPassRec_counts ops hS hK hfi hwrap hs₁
  obtain ⟨-, -, hj⟩ := wrap_front hS hfi hwrap r.exprs.length
  have hS₁ := relistPlain_stageInv hS hK hfi hj
  obtain ⟨-, -, -, hc, -⟩ := passRec_counts hS₁ hs₁
  have hc' : (r.wrapPassRec k fi ops).treeCrossings =
      ((r.relistPlain fi (r.wrapJ fi)).passRec k).treeCrossings := rfl
  have hc₁ : (r.relistPlain fi (r.wrapJ fi)).treeCrossings = r.treeCrossings := rfl
  have hp := wrapPassRec_potential_items ops hS hK hfi hwrap hs₁
  have hm₁ := passMoved_le_front hS hK hfi hwrap hs₁
  have hm₂ := relistFront_length_le hS hfi (r.wrapJ fi)
  have hm₃ := passMoved_length_eq (r := r) (k := k)
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, hp, ?_, fun hr => ?_⟩
  · rw [hc', hc, hc₁]; omega
  · rw [hc', hc, hc₁]; split <;> omega
  · rw [h8]; omega
  · have h₁ : (r.relistPlain fi (r.wrapJ fi)).ReadoutsSplit := hr
    have h₂ := passRec_readoutsSplit hS₁ hs₁ h₁
    exact Record.readoutsSplit_of_leaves h₂ ⟨_, rfl⟩ fun t ht o ho => ⟨t, ht, ho⟩

end Spec

end SymPlGH.Paper.Section14Record
