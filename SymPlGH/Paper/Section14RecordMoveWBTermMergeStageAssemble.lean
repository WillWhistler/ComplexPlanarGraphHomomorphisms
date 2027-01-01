module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageReads

/-!
# The unshaded bigon on records: the invariants between the stages from their parts (Theorem 14.10)

The invariants between the stages hold for a record with the invariants of the expressions through the contents, the
tree facts, the items naming the trees, the entries starting with their stretches, and contents spelling their
readings (`stageInv_of_parts`). A content read along its reading (`Record.FaceAt`) spells it
(`faceContent_of_faceAt`); so does a content of a record extended by the merge, on an old face (`faceContent_of_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- The content facts of a face: its target items stand at the items of its reading and spell it. -/
def FaceContent (K : RecordKit) (s : Record) (f : List ℕ × List (List RItem) × ℕ) : Prop :=
  (∃ its : List (List Item), s.exprLegs K f.2.2 = some ([], its.flatten) ∧
    List.Forall₂ (fun (it : RItem) (l : List Item) =>
      (itemsWord s.program l).length = (s.program.word it.node).length) (Record.faceReading f) its) ∧
  (nodeValue K s f.2.2).tgt = (Record.faceReading f).flatMap s.itemWord

/-- **The invariants between the stages from their parts.** -/
theorem stageInv_of_parts {Z : Record}
    (g : Z.GState K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (tB : ∀ t ∈ Z.trees, t.NodesBelow Z.program.length) (tF : ∀ t ∈ Z.trees, t.ReadoutsFit Z.program)
    (tK : (Z.rtrees.flatMap RTree.keys).Nodup)
    (tV : ∀ v ∈ Z.vertexTrees, 0 < v.2.leaves ∨ v.2 = .equality .nil)
    (tS : (Z.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ Z.stretches, s.1 < Z.graph.count)
    (tSh : ∀ s ∈ Z.stretches, Z.graph.shaded.getD s.1 false = true)
    (tFa : (Z.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ Z.faces, ∀ x ∈ f.1, x < Z.graph.count) ∧
      ∀ f ∈ Z.faces, f.2.1.length = f.1.length)
    (keyed : Z.ItemsKeyed) (iot : ∀ it ∈ Z.allItems, it ∈ Z.rtrees.flatMap RTree.ritems)
    (hE : Z.EntriesStart) (hc : ∀ f ∈ Z.faces, FaceContent K Z f) : StageInv K letters Z :=
  { backward := g.old.backward
    treesBelow := tB
    fit := tF
    keyed := keyed
    typed := g.old.typed
    exprsBelow := g.old.below
    exprLinear := g.linear
    exprBackward := g.exprBackward
    contentsFree := g.contentsFree
    contentItems := fun f hf => (hc f hf).1
    stretchesKeyed := tS
    facesNodup := tFa
    keysNodup := tK
    wordsNonempty := g.ne
    formItems := g.formItems
    mapsFree := g.mapsFree
    formsNodup := g.formsNodup
    formsInBanks := fun fm hfm => g.banks fm hfm
    formsGen := g.gen
    exprTyped := g.exprTyped
    entriesStart := hE
    fixedArity := g.fixedArity
    programOn := g.on
    itemsOfTrees := iot
    vertexLeaves := tV
    stretchesShaded := tSh
    contentLetters := fun f hf => by rw [(hc f hf).2, List.map_flatMap]
    belowSep := g.belowSep
    contentWord := fun f hf => (hc f hf).2 }

theorem forall₂_imp_mem_mg {α β : Type} {R R' : α → β → Prop} :
    ∀ {L : List α} {G : List β}, List.Forall₂ R L G → (∀ a b, a ∈ L → b ∈ G → R a b → R' a b) →
      List.Forall₂ R' L G
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h hr, f => .cons (f _ _ List.mem_cons_self List.mem_cons_self h)
      (forall₂_imp_mem_mg hr fun a b ha hb => f a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb))

theorem flatten_words_of_forall₂_mg {ws : WordProgram} {W : RItem → Word} :
    ∀ {L : List RItem} {G : List (List Item)}, List.Forall₂ (fun it l => itemsWord ws l = W it) L G →
      (G.map (itemsWord ws)).flatten = L.flatMap W
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hr => by
    rw [List.map_cons, List.flatten_cons, List.flatMap_cons, h, flatten_words_of_forall₂_mg hr]

/-- **A content read along its reading spells it**, when the strings `W` of its items are their strings. -/
theorem faceContent_of_faceAt {Z : Record} {W : RItem → Word}
    (g : Z.GState K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    {j : ℕ} (hj : j < Z.faces.length) (A : Z.FaceAt K j (Record.faceReading (Z.faces[j]'hj)) W)
    (hW : ∀ it ∈ Record.faceReading (Z.faces[j]'hj), Z.itemWord it = W it) : FaceContent K Z (Z.faces[j]'hj) := by
  obtain ⟨fm, hfo, S, G, hc, -, hF, -⟩ := A
  obtain ⟨hmem, hnode⟩ := Record.formOfNode_mem_node hfo
  have hcon : Z.contentOf j = (Z.faces[j]'hj).2.2 := by
    simp only [Record.contentOf]; rw [List.getD_eq_getElem _ _ hj]
  rw [hnode, hcon] at hc
  obtain ⟨cs, ct, hce, -, hct, -⟩ := g.old.typed (Z.faces[j]'hj).2.2 (by
    rw [← hcon, ← hnode]; exact (g.sound fm hmem).1)
  rw [hc] at hce
  simp only [Option.some.injEq, Prod.mk.injEq] at hce
  obtain ⟨rfl, rfl⟩ := hce
  refine ⟨⟨G, hc, ?_⟩, ?_⟩
  · refine forall₂_imp_mem_mg hF fun it l hit _ h => ?_
    rw [h, ← hW it hit, Record.itemWord_length]
  · rw [← hct, Record.FaceAt.itemsWord_flatten, flatten_words_of_forall₂_mg hF]
    exact List.flatMap_congr fun it h => (hW it h).symm

/-- **A content of a record extended by the merge, on an old face, spells its reading.** -/
theorem faceContent_of_old {r Z : Record} (hS : StageInv K letters r) (hK : K.DetachedLocal) (hext : r.Extends Z)
    {f₀ f : List ℕ × List (List RItem) × ℕ} (hf₀ : f₀ ∈ r.faces) (he : f.2.1 = f₀.2.1) (hc : f.2.2 = f₀.2.2)
    (hW : ∀ it ∈ Record.faceReading f, Z.itemWord it = r.itemWord it) : FaceContent K Z f := by
  have hO : OldExprs K r := ⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩
  have hon := itemsOn_of_wellTyped hS.typed
  obtain ⟨more, hmore⟩ := hext.program
  obtain ⟨its, hl, hF₂⟩ := hS.contentItems f₀ hf₀
  have hr : Record.faceReading f = Record.faceReading f₀ := by unfold Record.faceReading; rw [he]
  have hlt : f₀.2.2 < r.exprs.length := exprLegs_lt_of_some' hl
  have hnode : ∀ it ∈ r.allItems, it.node < r.program.length := allItems_node_lt_mg hS
  have hin : ∀ it ∈ Record.faceReading f₀, it.node < r.program.length := fun it h =>
    hnode it (mem_allItems_of_reading_mg hf₀ h)
  obtain ⟨cs, ct, hce, -, hct, hcon'⟩ := hS.typed f₀.2.2 hlt
  rw [hl] at hce
  simp only [Option.some.injEq, Prod.mk.injEq] at hce
  obtain ⟨rfl, rfl⟩ := hce
  refine ⟨⟨its, ?_, ?_⟩, ?_⟩
  · rw [hc, exprLegs_extend hK hext hS.backward hS.exprsBelow hon _ hlt, hl]
  · rw [hr, hmore]
    refine forall₂_imp_mem_mg hF₂ fun it l hit hl' h => ?_
    rw [itemsWord_append_prog _ _ _ (fun x hx => hcon' x (List.mem_append_right _
      (List.mem_flatten.mpr ⟨l, hl', hx⟩))), WordProgram.word_append _ _ (hin it hit)]
    exact h
  · rw [hc, nodeValue_extend hK hext hS.backward hS.exprsBelow _ hlt, hS.contentWord f₀ hf₀, ← hr]
    exact List.flatMap_congr fun it h => (hW it h).symm

end SymPlGH.Paper.Section14Record
