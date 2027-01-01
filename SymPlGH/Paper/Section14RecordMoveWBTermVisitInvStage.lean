module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvCount

/-!
# The unshaded bigon on records: the visit keeps the invariants between the stages (Theorem 14.10, `The diagram`)

At a place as `VisitSpot` says, the record after the visit (`WBVisitKeys.visitRecord`) keeps the invariants between
the stages and has sound forms (`visitRecord_stageInv`); it keeps the dart code, the exponent, the leaves, the corner
and readout leaves and the number of vertex trees, adds at most one crossing for each corner leaf, each vertex and each
hanging tree, writes at most one program node for each dart and one more besides three for each crossing it adds, and
one expression node for each dart, two for each hanging tree and five for each dart and five more
(`visitRecord_counts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem flatten_eq_of_forall₂ {ws : WordProgram} {W : RItem → Word} :
    ∀ {L : List RItem} {G : List (List Item)}, List.Forall₂ (fun it l => itemsWord ws l = W it) L G →
      (G.map (itemsWord ws)).flatten = L.flatMap W
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hr => by
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, h, flatten_eq_of_forall₂ hr]

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

section Main

variable (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hs : VisitSpot r V) (hK : K.DetachedLocal)
  (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
  (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (hrot : ops.rotInv = true)
include hS hF hs hK hdim PL M hbl hrot

theorem visitRecord_main :
    (V.visitRecord r ops).GState K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f) ∧
      (∀ fi < r.faces.length, (V.visitRecord r ops).FaceAt K fi (Record.faceReading (V.faceAfter r (faceAt r fi)))
        (V.visitBase r).itemWord) ∧
      (V.visitRecord r ops).exprs.length = r.exprs.length + ((List.range r.faces.length).map (V.faceExprs r)).sum ∧
      (∃ more : WordProgram, more.length ≤ ((List.range r.faces.length).map (V.faceProg r)).sum ∧
        (V.visitRecord r ops).program = r.program ++ more) :=
  V.visitRecord_contents r hK hdim PL ops hrot M hbl (fun a => Record.itemWord_length _ a) hs.PQ_lt
    (fun fi hfi => faceFacts hs hS hfi) (visitBase_gstate hS hF hK) (fun fi hfi => visitBase_faceAt hs hS hF hfi)

end Main

theorem visitRecord_faces_length {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops' : KitFormOps K' Kt' letters' bank Gen) :
    (V.visitRecord r ops').faces.length = r.faces.length := by
  rw [(V.shapeKept_visitRecord r ops').length_faces]; simp

theorem visitRecord_face_shape {K' : RecordKit} {Kt' : OpenKit} {letters' : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops' : KitFormOps K' Kt' letters' bank Gen) {fi : ℕ}
    (hfi : fi < (V.visitRecord r ops').faces.length) :
    ((V.visitRecord r ops').faces[fi]).2.1 = (V.faceAfter r (faceAt r fi)).2.1 := by
  have h := congrArg (fun l => l[fi]?) (V.visitRecord_shape r ops')
  simp only [List.getElem?_map] at h
  rw [List.getElem?_eq_getElem hfi] at h
  have hfi' : fi < r.faces.length := by rwa [visitRecord_faces_length] at hfi
  rw [List.getElem?_eq_getElem hfi'] at h
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  rw [h.2]
  unfold faceAt; rw [List.getD_eq_getElem _ _ hfi']

/-- The items of the new readings lie on the program before the visit. -/
theorem newReading_node_lt (hS : StageInv K letters r) (hs : VisitSpot r V) {fi : ℕ} (hfi : fi < r.faces.length)
    {it : RItem} (h : it ∈ Record.faceReading (V.faceAfter r (faceAt r fi))) : it.node < r.program.length := by
  have hm := reading_mem_visitBase_items hfi h
  have hT := visitBase_itemsOfTrees hs hS.facesNodup.2.1 hS.facesNodup.2.2 hS.itemsOfTrees it hm
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hT
  exact RTree.ritem_node_lt t (V.visitBase_treesBelow r hs.PQ_lt hS.treesBelow t ht) it hit

theorem itemWord_extend {s s' : Record} (hr : s'.rtrees = s.rtrees) {more : WordProgram}
    (hp : s'.program = s.program ++ more) {it : RItem} (h : it.node < s.program.length) :
    s'.itemWord it = s.itemWord it := by
  unfold Record.itemWord crossWord
  rw [hr, hp, WordProgram.word_append _ _ h]

section Main'

variable (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hs : VisitSpot r V) (hK : K.DetachedLocal)
  (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
  (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (hrot : ops.rotInv = true)
include hS hF hs hK hdim PL M hbl hrot

/-- **The contents after the visit spell their new readings.** -/
theorem visitRecord_contentFacts : ∀ f ∈ (V.visitRecord r ops).faces,
    (∃ its : List (List Item), (V.visitRecord r ops).exprLegs K f.2.2 = some ([], its.flatten) ∧
      List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord (V.visitRecord r ops).program l).length =
        ((V.visitRecord r ops).program.word it.node).length) (Record.faceReading f) its) ∧
    (nodeValue K (V.visitRecord r ops) f.2.2).tgt =
      (Record.faceReading f).flatMap (V.visitRecord r ops).itemWord := by
  obtain ⟨hG, hFa, -, ⟨more, -, hprog⟩⟩ := visitRecord_main hS hF hs hK hdim PL M hbl ops hrot
  intro f hf
  obtain ⟨fi, hfi, rfl⟩ := List.mem_iff_getElem.mp hf
  have hfi' : fi < r.faces.length := by rwa [visitRecord_faces_length] at hfi
  obtain ⟨fm, hfo, S, G, hc, -, hW, hG'⟩ := hFa fi hfi'
  obtain ⟨-, hnode⟩ := Record.formOfNode_mem_node hfo
  have hcon : (V.visitRecord r ops).contentOf fi = ((V.visitRecord r ops).faces[fi]).2.2 := by
    simp only [Record.contentOf]; rw [List.getD_eq_getElem _ _ hfi]
  rw [hnode, hcon] at hc
  have hread : Record.faceReading ((V.visitRecord r ops).faces[fi]) =
      Record.faceReading (V.faceAfter r (faceAt r fi)) := by
    unfold Record.faceReading; rw [visitRecord_face_shape ops hfi]
  rw [hread]
  have hlt := fun it (h : it ∈ Record.faceReading (V.faceAfter r (faceAt r fi))) => newReading_node_lt hS hs hfi' h
  have hiw : ∀ it ∈ Record.faceReading (V.faceAfter r (faceAt r fi)),
      (V.visitRecord r ops).itemWord it = (V.visitBase r).itemWord it :=
    fun it h => itemWord_extend (V.visitRecord_rtrees r ops) hprog (hlt it h)
  refine ⟨⟨G, hc, ?_⟩, ?_⟩
  · have key : ∀ (L : List RItem) (G : List (List Item)), (∀ it ∈ L, it.node < r.program.length) →
        List.Forall₂ (fun it l => itemsWord (V.visitRecord r ops).program l = (V.visitBase r).itemWord it) L G →
        List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord (V.visitRecord r ops).program l).length =
          ((V.visitRecord r ops).program.word it.node).length) L G := by
      intro L G hL hG
      induction hG with
      | nil => exact .nil
      | cons h _ ih =>
        refine .cons ?_ (ih fun it hit => hL it (List.mem_cons_of_mem _ hit))
        rw [h, Record.itemWord_length, hprog, WordProgram.word_append _ _ (hL _ List.mem_cons_self)]
        rfl
    exact key _ _ hlt hW
  · obtain ⟨src, tgt, he, -, ht, -⟩ := hG.old.typed _ (by
      have := (hG.sound fm (Record.formOfNode_mem_node hfo).1).1; rwa [hnode, hcon] at this)
    rw [hc] at he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    rw [← ht, Record.FaceAt.itemsWord_flatten, flatten_eq_of_forall₂ hW]
    exact flatMap_congr_mem fun it h => (hiw it h).symm

/-- **The visit keeps the invariants between the stages and the sound forms.** -/
theorem visitRecord_stageInv :
    StageInv K letters (V.visitRecord r ops) ∧ (V.visitRecord r ops).FormsSound K Kt := by
  obtain ⟨hG, -, -, ⟨more, -, hprog⟩⟩ := visitRecord_main hS hF hs hK hdim PL M hbl ops hrot
  have hC := visitRecord_contentFacts hS hF hs hK hdim PL M hbl ops hrot
  have hlen : r.program.length ≤ (V.visitRecord r ops).program.length := by rw [hprog]; simp
  refine ⟨{ backward := hG.old.backward
            treesBelow := ?_
            fit := ?_
            keyed := ?_
            typed := hG.old.typed
            exprsBelow := hG.old.below
            exprLinear := hG.linear
            exprBackward := hG.exprBackward
            contentsFree := hG.contentsFree
            contentItems := fun f hf => (hC f hf).1
            stretchesKeyed := V.visitRecord_stretchesKeyed ops hS.stretchesKeyed
            facesNodup := V.visitRecord_facesNodup ops hS.facesNodup
            keysNodup := ?_
            wordsNonempty := hG.ne
            formItems := hG.formItems
            mapsFree := hG.mapsFree
            formsNodup := hG.formsNodup
            formsInBanks := fun fm hfm => hG.banks fm hfm
            formsGen := hG.gen
            exprTyped := hG.exprTyped
            entriesStart := V.visitRecord_entriesStart ops hS.facesNodup.2.2
            fixedArity := hG.fixedArity
            programOn := hG.on
            itemsOfTrees := ?_
            vertexLeaves := ?_
            stretchesShaded := V.visitRecord_stretchesShaded ops hS.stretchesShaded
            contentLetters := fun f hf => by rw [(hC f hf).2, List.map_flatMap]
            belowSep := hG.belowSep
            contentWord := fun f hf => (hC f hf).2 },
    (formsSound_iff K Kt _).mpr ⟨hG.sound, hG.hasForm⟩⟩
  · rw [V.visitRecord_trees r ops]
    intro t ht
    exact RTree.nodesBelow_le hlen t (V.visitBase_treesBelow r hs.PQ_lt hS.treesBelow t ht)
  · rw [V.visitRecord_trees r ops, hprog]
    refine V.visitBase_fit r fun t ht => ?_
    exact RTree.readoutsFit_append r.program more hS.backward t (hS.treesBelow t ht) (hS.fit t ht)
  · have e₁ := V.visitRecord_allItems r ops
    have e₂ := V.visitRecord_trees r ops
    have hk := visitBase_itemsKeyed hs hS.facesNodup hS.entriesStart hS.keyed hS.itemsOfTrees
    unfold Record.ItemsKeyed Record.crossingKeys Record.readoutKeys at hk ⊢
    rw [e₁, e₂]
    exact hk
  · rw [V.visitRecord_rtrees r ops]; exact visitBase_keysNodup hs hS.keysNodup hS.stretchesKeyed
  · rw [V.visitRecord_allItems r ops, V.visitRecord_rtrees r ops]
    exact visitBase_itemsOfTrees hs hS.facesNodup.2.1 hS.facesNodup.2.2 hS.itemsOfTrees
  · rw [V.visitRecord_vertexTrees r ops]
    exact V.visitBase_vertexLeaves r hs.root_leaves hS.vertexLeaves

/-- **The counts of the visit.** -/
theorem visitRecord_counts :
    (V.visitRecord r ops).graph = r.graph ∧ (V.visitRecord r ops).q = r.q ∧
      (V.visitRecord r ops).treeCorners = r.treeCorners ∧ (V.visitRecord r ops).treeReadouts = r.treeReadouts ∧
      (V.visitRecord r ops).vertexTrees.length = r.vertexTrees.length ∧
      (V.visitRecord r ops).treeLeaves = r.treeLeaves ∧
      (V.visitRecord r ops).programNodes + 3 * (V.visitRecord r ops).treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + 3 * (r.treeCorners + r.vertexTrees.length + r.hangCount) +
          (r.graph.count + 1) + (2 * r.treeCrossings + r.treeReadouts) ∧
      (V.visitRecord r ops).treeCrossings ≤ r.treeCrossings + r.treeCorners + r.vertexTrees.length + r.hangCount ∧
      (V.visitRecord r ops).exprNodes ≤
        r.exprNodes + r.graph.count + 2 * r.hangCount + 5 * (r.graph.count + 1) +
          5 * (2 * r.treeCrossings + r.treeReadouts) + 10 := by
  obtain ⟨-, -, hex, ⟨more, hmore, hprog⟩⟩ := visitRecord_main hS hF hs hK hdim PL M hbl ops hrot
  have htr := V.visitRecord_trees r ops
  have hcr : (V.visitRecord r ops).treeCrossings ≤
      r.treeCrossings + r.treeCorners + r.vertexTrees.length + r.hangCount := by
    have := V.visitBase_treeCrossings_le r
    unfold Record.treeCrossings at this ⊢; rw [htr]; exact this
  -- the rotations
  have hprog_le : ∀ fi, V.faceProg r fi ≤ V.faceRots r fi := by
    intro fi
    unfold faceProg faceRots stepItems stepWraps faceAt
    simp only [List.length_map, List.length_take]
    have := Nat.min_le_left (V.shift r (V.faceCups r (r.faces.getD fi ([], [], 0)))
      (Record.faceReading (r.faces.getD fi ([], [], 0))) (Record.faceReading (V.faceAfter r (r.faces.getD fi ([], [], 0)))))
      (Record.faceReading (r.faces.getD fi ([], [], 0))).length
    split <;> omega
  have hrots : ((List.range r.faces.length).map (V.faceProg r)).sum ≤
      r.graph.count + 1 + (2 * r.treeCrossings + r.treeReadouts) :=
    le_trans (sum_map_le_of_le _ _ _ fun fi _ => hprog_le fi) hs.rots
  -- the cups
  have hcups := sum_stepCups_le r V hs hS
  have htag := tagCups_le r V hs
  have hhalf := hs.host_half
  have hfe : ((List.range r.faces.length).map (V.faceExprs r)).sum =
      5 * ((List.range r.faces.length).map (V.faceProg r)).sum +
        2 * ((List.range r.faces.length).map fun fi => (V.stepCups r fi).length).sum := by
    have e : (V.faceExprs r) = fun fi => 5 * V.faceProg r fi + 2 * (V.stepCups r fi).length := by
      funext fi; unfold faceExprs faceProg; split <;> ring
    rw [e, sum_map_add', List.sum_map_mul_left, List.sum_map_mul_left]
  refine ⟨V.visitRecord_graph r ops, V.visitRecord_q r ops, ?_, ?_, by rw [V.visitRecord_vertexTrees r ops]; simp,
    ?_, ?_, hcr, ?_⟩
  · unfold Record.treeCorners; rw [htr]; exact V.visitBase_treeCorners r
  · unfold Record.treeReadouts; rw [htr]; exact V.visitBase_treeReadouts r
  · unfold Record.treeLeaves; rw [htr]; exact V.visitBase_treeLeaves r
  · unfold Record.programNodes
    rw [hprog, List.length_append]
    omega
  · unfold Record.exprNodes
    rw [hex, hfe]
    omega

end Main'

end WBVisitKeys

end SymPlGH.Paper.Section14Record
