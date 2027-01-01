module

public import SymPlGH.Paper.Section14RecordMoveWBClearWrapGhostPass
public import SymPlGH.Paper.Section14RecordMoveWBBareSpec
public import SymPlGH.Paper.Section14RecordNormSpec

/-!
# Nodes appended to the program (proof of Theorem 14.10, `Clearing`)

Appending nodes to the program (`Record.pushWords`), referring backwards and writing nonempty words of the listed
letters, keeps the invariants between the stages (`pushWords_stageInv`), the sound forms (`pushWords_formsSoundOff`)
and the facts of a form set aside (`pushWords_ghost`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **Nodes appended to the program.** -/
def Record.pushWords (s : Record) (more : WordProgram) : Record := { s with program := s.program ++ more }

mutual
theorem RTree.node_lt_of_ritems_wb {b : ℕ} : ∀ (t : RTree), t.NodesBelow b → ∀ it ∈ t.ritems, it.node < b
  | .equality cs, h, it, hit => RForest.node_lt_of_ritems_wb cs h it hit
  | .crossing key p inv c, h, it, hit => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · exact h.1
    · exact RTree.node_lt_of_ritems_wb c h.2 it hit
    · exact h.1
  | .readout key k p dd, h, it, hit => by
    simp only [RTree.ritems, List.mem_singleton] at hit
    subst hit; exact h
  | .corner _, _, it, hit => by simp [RTree.ritems] at hit

theorem RForest.node_lt_of_ritems_wb {b : ℕ} : ∀ (cs : RForest), cs.NodesBelow b → ∀ it ∈ cs.ritems, it.node < b
  | .nil, _, it, hit => by simp [RForest.ritems] at hit
  | .cons t rest, h, it, hit => by
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · exact RTree.node_lt_of_ritems_wb t h.1 it hit
    · exact RForest.node_lt_of_ritems_wb rest h.2 it hit
end

theorem below_eq_of_exprs_wb {r r' : Record} (h : r'.exprs = r.exprs) : r'.below = r.below := by
  funext F
  induction F with
  | zero => rfl
  | succ F ih => funext i; rw [below_succ', below_succ', h, ih]

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {s : Record} {more : WordProgram}

section Push

variable (hS : StageInv K letters s) (hK : K.DetachedLocal)

theorem pushWords_extends : s.Extends (s.pushWords more) := ⟨⟨more, rfl⟩, ⟨[], by simp [Record.pushWords]⟩⟩

include hS hK in
theorem pushWords_value (i : ℕ) (hi : i < s.exprs.length) : nodeValue K (s.pushWords more) i = nodeValue K s i :=
  nodeValue_extend hK pushWords_extends hS.backward hS.exprsBelow i hi

include hS hK in
theorem pushWords_legs (i : ℕ) (hi : i < s.exprs.length) :
    (s.pushWords more).exprLegs K i = s.exprLegs K i :=
  exprLegs_extend hK pushWords_extends hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) i hi

include hS in
/-- The items of the readings name nodes of the old program. -/
theorem stage_item_node_lt : ∀ it ∈ s.allItems, it.node < s.program.length := by
  intro it hit
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hit)
  exact RTree.node_lt_of_ritems_wb t (hS.treesBelow t ht) it hit'

include hS in
theorem pushWords_itemWord (it : RItem) (hit : it ∈ s.allItems) : (s.pushWords more).itemWord it = s.itemWord it := by
  have hl := stage_item_node_lt hS it hit
  unfold Record.itemWord
  simp only [Record.pushWords]
  rw [show (s.rtrees.map (RTree.invOf it.key)) = ((s.pushWords more).rtrees.map (RTree.invOf it.key)) from rfl]
  split <;> simp only [crossWord, WordProgram.word_append _ _ hl] <;> rfl

include hS hK in
/-- **Appending nodes to the program keeps the invariants between the stages.** -/
theorem pushWords_stageInv (hB : Backward (s.program ++ more))
    (hne : ∀ p < (s.program ++ more).length, (s.program ++ more).word p ≠ [])
    (hon : ∀ p < (s.program ++ more).length, MagicBlocks.OnWord letters ((s.program ++ more).word p)) :
    StageInv K letters (s.pushWords more) := by
  have hext : s.Extends (s.pushWords more) := pushWords_extends
  have hO : OldExprs K s := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  have hlen : s.program.length ≤ (s.program ++ more).length := by simp
  have hfaceItem : ∀ f ∈ s.faces, ∀ it ∈ Record.faceReading f, it ∈ s.allItems := by
    intro f hf it hit
    unfold Record.faceReading at hit
    exact List.mem_flatMap.mpr ⟨f, hf, (List.reverse_perm _).flatten.subset hit⟩
  have hcont : ∀ f ∈ s.faces, f.2.2 < s.exprs.length := fun f hf => by
    obtain ⟨its, hl, -⟩ := hS.contentItems f hf
    exact lt_of_exprLegs_some hl
  have hrd : ∀ f ∈ s.faces, (Record.faceReading f).flatMap (s.pushWords more).itemWord =
      (Record.faceReading f).flatMap s.itemWord := fun f hf =>
    List.flatMap_congr fun it hit => pushWords_itemWord hS it (hfaceItem f hf it hit)
  refine
    { backward := hB
      treesBelow := fun t ht => RTree.nodesBelow_le hlen t (hS.treesBelow t ht)
      fit := fun t ht => RTree.readoutsFit_append s.program more hS.backward t (hS.treesBelow t ht) (hS.fit t ht)
      keyed := hS.keyed
      typed := wellTyped_extend hO hext fun i h₁ h₂ => by simp [Record.pushWords] at h₂; omega
      exprsBelow := fun e he => ENode.nodesBelow_mono hlen e (hS.exprsBelow e he)
      exprLinear := hS.exprLinear
      exprBackward := hS.exprBackward
      contentsFree := hS.contentsFree
      contentItems := ?_
      stretchesKeyed := hS.stretchesKeyed
      facesNodup := hS.facesNodup
      keysNodup := hS.keysNodup
      wordsNonempty := hne
      formItems := ?_
      mapsFree := hS.mapsFree
      formsNodup := hS.formsNodup
      formsInBanks := hS.formsInBanks
      formsGen := ?_
      exprTyped := exprTyped_extend hO hext hS.exprTyped hS.exprBackward fun i h₁ h₂ => by
        simp [Record.pushWords] at h₁; omega
      entriesStart := hS.entriesStart
      fixedArity := ?_
      programOn := hon
      itemsOfTrees := hS.itemsOfTrees
      vertexLeaves := hS.vertexLeaves
      stretchesShaded := hS.stretchesShaded
      contentLetters := ?_
      belowSep := by
        unfold Record.BelowSep
        rw [below_eq_of_exprs_wb (r := s) (r' := s.pushWords more) rfl]
        exact hS.belowSep
      contentWord := ?_ }
  · intro f hf
    obtain ⟨its, hl, hF⟩ := hS.contentItems f hf
    refine ⟨its, by rw [pushWords_legs hS hK _ (hcont f hf), hl], ?_⟩
    obtain ⟨src, tgt, he, -, -, hon'⟩ := hS.typed _ (hcont f hf)
    rw [hl] at he; cases he
    rw [List.forall₂_iff_zip] at hF ⊢
    refine ⟨hF.1, fun {a b} hab => ?_⟩
    have ha := (List.of_mem_zip hab).1
    have hb := (List.of_mem_zip hab).2
    show (itemsWord (s.program ++ more) b).length = ((s.program ++ more).word a.node).length
    rw [itemsWord_append_prog _ _ _ fun it hit => hon' it (List.mem_append_right _ (List.mem_flatten.mpr ⟨b, hb, hit⟩)),
      WordProgram.word_append _ _ (stage_item_node_lt hS a (hfaceItem f hf a ha))]
    exact hF.2 hab
  · intro fm hfm
    obtain ⟨src, tgt, h1, h2⟩ := hS.formItems fm hfm
    obtain ⟨n1, n2⟩ := form_lt' hS hfm
    exact ⟨src, tgt, by rw [pushWords_legs hS hK _ n1, h1], by rw [pushWords_legs hS hK _ n2, h2]⟩
  · intro fm hfm
    rw [pushWords_value hS hK _ (form_lt' hS hfm).2]; exact hS.formsGen fm hfm
  · intro e he
    have hb := hS.exprsBelow e he
    have hf := hS.fixedArity e he
    cases e <;> simp only [ENode.NodesBelow] at hb hf ⊢
    · simp only [Record.pushWords]; rwa [legWord_append _ _ _ hb.1, legWord_append _ _ _ hb.2]
    · simp only [Record.pushWords]; rwa [legWord_append _ _ _ hb.1, legWord_append _ _ _ hb.2]
  · intro f hf
    rw [pushWords_value hS hK _ (hcont f hf),
      List.flatMap_congr fun it hit => by rw [pushWords_itemWord hS it (hfaceItem f hf it hit)]]
    exact hS.contentLetters f hf
  · intro f hf
    rw [pushWords_value hS hK _ (hcont f hf), hrd f hf]
    exact hS.contentWord f hf

include hS hK in
theorem pushWords_formsSoundOff {n : ℕ} (hF : s.FormsSoundOff K Kt n) : (s.pushWords more).FormsSoundOff K Kt n :=
  ⟨fun fm hfm => (hF.1 fm hfm).extend' ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩ pushWords_extends, hF.2⟩

include hS hK in
theorem pushWords_ghost {fm : BVForm} {n kk : ℕ} {T₁ T₂ : List Item} (hG : WrapGhost K Kt s fm n kk T₁ T₂) :
    WrapGhost K Kt (s.pushWords more) fm n kk T₁ T₂ := by
  have hO : OldExprs K s := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  have hnl := hG.sound.1
  have hml := hG.sound.2.1
  have hb := below_eq_of_exprs_wb (r := s) (r' := s.pushWords more) rfl
  refine ⟨hG.sound.extend' hO pushWords_extends, hG.free, by rw [hb]; exact hG.belowNodup, by rw [hb]; exact hG.forms, by rw [hb]; exact hG.faces,
    hG.node, ?_, ?_, ?_, ?_, ?_, hG.banks, ?_⟩
  · show (itemsWord (s.program ++ more) T₁).length = kk
    rw [itemsWord_append_prog _ _ _ fun it hit => hG.inProgram it (List.mem_append_left _ hit)]
    exact hG.letters
  · rw [pushWords_legs hS hK _ hnl]; exact hG.nodeLegs
  · obtain ⟨S, h⟩ := hG.mapLegs; exact ⟨S, by rw [pushWords_legs hS hK _ hml]; exact h⟩
  · intro it hit
    show it.word (s.program ++ more) ≠ []
    rw [Item.word_append _ _ _ (hG.inProgram it (List.mem_append_left _ hit))]; exact hG.ne it hit
  · intro it hit; exact (hG.inProgram it hit).append more
  · rw [pushWords_value hS hK _ hml]; exact hG.gen

end Push

end SymPlGH.Paper.Section14Record
