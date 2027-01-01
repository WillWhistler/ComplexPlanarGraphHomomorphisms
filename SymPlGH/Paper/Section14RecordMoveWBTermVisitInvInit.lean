module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvWords2

/-!
# The unshaded bigon on records: the record before the contents of the visit (Theorem 14.10, `The diagram`)

The record `WBVisitKeys.visitBase` has the program, the expressions and the forms of the record before the visit, and
its faces keep their contents. So it keeps the invariants of the expressions (`visitBase_gstate`), and the content of
every face is read along the old reading of the face, each group of items spelling the string its item reads after
the visit (`visitBase_faceAt`): the old items keep their strings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

mutual
theorem RTree.ritem_node_lt {b : ℕ} : ∀ (t : RTree), t.NodesBelow b → ∀ it ∈ t.ritems, it.node < b
  | .equality cs, h, it, hit => RForest.ritem_node_lt cs h it hit
  | .crossing key p inv c, h, it, hit => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hit
    rcases hit with rfl | hit | rfl
    · exact h.1
    · exact RTree.ritem_node_lt c h.2 it hit
    · exact h.1
  | .readout _ _ p _, h, it, hit => by
    simp only [RTree.ritems, List.mem_singleton] at hit; subst hit; exact h
  | .corner _, _, it, hit => by simp [RTree.ritems] at hit
theorem RForest.ritem_node_lt {b : ℕ} : ∀ (cs : RForest), cs.NodesBelow b → ∀ it ∈ cs.ritems, it.node < b
  | .nil, _, it, hit => by simp [RForest.ritems] at hit
  | .cons t rest, h, it, hit => by
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · exact RTree.ritem_node_lt t h.1 it hit
    · exact RForest.ritem_node_lt rest h.2 it hit
end

theorem forall₂_words_of_lengths {ws : WordProgram} {F : RItem → Word} :
    ∀ {L : List RItem} {G : List (List Item)},
      List.Forall₂ (fun it l => (itemsWord ws l).length = (F it).length) L G →
      (G.map (itemsWord ws)).flatten = L.flatMap F → List.Forall₂ (fun it l => itemsWord ws l = F it) L G
  | [], [], .nil, _ => .nil
  | it :: L, l :: G, .cons h hr, he => by
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons] at he
    obtain ⟨e₁, e₂⟩ := List.append_inj he h
    exact .cons e₁ (forall₂_words_of_lengths hr e₂)

theorem item_word_ne {ws : WordProgram} (hne : ∀ p < ws.length, ws.word p ≠ []) {x : Item} (hx : x.InProgram ws) :
    x.word ws ≠ [] := by
  cases x with
  | node p b =>
    have := hne p hx
    cases b <;> simp [Item.word, WordNode.dualWord, this]
  | wire a => simp [Item.word]

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

theorem mem_visitBase_faces {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ (V.visitBase r).faces) :
    ∃ f₀ ∈ r.faces, f = V.faceAfter r f₀ ∧ f.2.2 = f₀.2.2 := by
  simp only [visitBase_faces, List.mem_map] at hf
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  exact ⟨f₀, hf₀, rfl, rfl⟩

theorem below_eq_of_exprs {s s' : Record} (h : s'.exprs = s.exprs) : s'.below = s.below := by
  funext F
  induction F with
  | zero => funext i; rfl
  | succ F ih => funext i; rw [below_succ', below_succ', h, ih]

theorem visitBase_contents : (V.visitBase r).faces.map (fun f => f.2.2) = r.faces.map (fun f => f.2.2) := by
  simp only [visitBase_faces, List.map_map]; rfl

/-- **The record before the contents keeps the invariants of the expressions.** -/
theorem visitBase_gstate (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) :
    (V.visitBase r).GState K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f) := by
  refine ⟨⟨hS.backward, hS.exprsBelow, hS.typed, hK⟩, hS.exprTyped, hS.exprBackward, hS.wordsNonempty, hS.programOn,
    hS.exprLinear, ⟨by rw [visitBase_contents]; exact hS.contentsFree.1, fun f hf => ?_⟩, fun fm hfm => ?_,
    hS.formsNodup, ⟨fun h hh => ⟨(hF.1 h hh).1, (hF.1 h hh).2.1⟩, fun f hf => ?_⟩, hS.formItems,
    fun fm hfm => ?_, fun fm hfm => hS.formsInBanks fm hfm, hS.formsGen, fun f hf => ?_, ?_, hS.fixedArity⟩
  · obtain ⟨f₀, hf₀, -, e⟩ := mem_visitBase_faces hf
    rw [e]; exact hS.contentsFree.2 f₀ hf₀
  · obtain ⟨a, b, c⟩ := hS.mapsFree fm hfm
    refine ⟨a, b, fun f hf => ?_⟩
    obtain ⟨f₀, hf₀, -, e⟩ := mem_visitBase_faces hf
    rw [e]; exact c f₀ hf₀
  · obtain ⟨f₀, hf₀, -, e⟩ := mem_visitBase_faces hf
    obtain ⟨h, hh, hn⟩ := hF.2 f₀ hf₀
    rw [e, ← hn]; exact (hF.1 h hh).1
  · obtain ⟨hn, hm, hsrc, hrest⟩ := hF.1 fm hfm
    exact ⟨hn, hm, hsrc, hrest⟩
  · obtain ⟨f₀, hf₀, -, e⟩ := mem_visitBase_faces hf
    obtain ⟨h, hh, hn⟩ := hF.2 f₀ hf₀
    exact ⟨h, hh, by rw [e, hn]⟩
  · obtain ⟨b₁, b₂, b₃⟩ := hS.belowSep
    have hbe : (V.visitBase r).below = r.below := below_eq_of_exprs rfl
    unfold Record.BelowSep
    rw [hbe]
    refine ⟨?_, b₂, fun f hf fm hfm hne x hx hx' => ?_⟩
    · have e : (V.visitBase r).faces.map (fun f => f.2.2) = r.faces.map (fun f => f.2.2) := visitBase_contents
      rw [e]; exact b₁
    · obtain ⟨f₀, hf₀, -, e⟩ := mem_visitBase_faces hf
      rw [e] at hne hx
      exact b₃ f₀ hf₀ fm hfm hne x hx hx'

/-- **The content of every face is read along its old reading**, with the strings after the visit. -/
theorem visitBase_faceAt (hs : VisitSpot r V) (hS : StageInv K letters r) (hF : r.FormsSound K Kt) {fi : ℕ}
    (hfi : fi < r.faces.length) :
    (V.visitBase r).FaceAt K fi (Record.faceReading (faceAt r fi)) (V.visitBase r).itemWord := by
  have hf₀ : faceAt r fi ∈ r.faces := by
    unfold faceAt; rw [List.getD_eq_getElem _ _ hfi]; exact List.getElem_mem _
  have hcon : (V.visitBase r).contentOf fi = (faceAt r fi).2.2 := by
    simp only [Record.contentOf, visitBase_faces]
    rw [List.getD_eq_getElem _ _ (by simpa using hfi), List.getElem_map]
    unfold faceAt; rw [List.getD_eq_getElem _ _ hfi]; rfl
  obtain ⟨fm, hfm, hn⟩ := hF.2 _ hf₀
  have hfo : (V.visitBase r).formOfNode ((V.visitBase r).contentOf fi) = some fm := by
    rw [hcon, ← hn]; exact Record.FaceAt.formOfNode_of_mem (r := V.visitBase r) hS.formsNodup.1 hfm
  obtain ⟨its, hl, hF₂⟩ := hS.contentItems _ hf₀
  obtain ⟨src, tgt, h₁, h₂⟩ := hS.formItems fm hfm
  rw [hn, hl] at h₁
  simp only [Option.some.injEq, Prod.mk.injEq] at h₁
  obtain ⟨-, rfl⟩ := h₁
  -- the map has the same items
  -- the groups of items spell the old strings
  obtain ⟨cs, ct, hce, -, hct, hcon'⟩ := hS.typed (faceAt r fi).2.2 (by rw [← hn]; exact (hF.1 fm hfm).1)
  rw [hl] at hce
  simp only [Option.some.injEq, Prod.mk.injEq] at hce
  obtain ⟨rfl, rfl⟩ := hce
  have hword := hS.contentWord _ hf₀
  rw [← hct, Record.FaceAt.itemsWord_flatten] at hword
  have hW : List.Forall₂ (fun it l => itemsWord r.program l = r.itemWord it) (Record.faceReading (faceAt r fi)) its :=
    forall₂_words_of_lengths (hF₂.imp fun it l h => by rw [h, Record.itemWord_length]) hword
  -- the old items keep their strings
  have hold : ∀ it ∈ Record.faceReading (faceAt r fi), (V.visitBase r).itemWord it = r.itemWord it := by
    intro it hit
    refine itemWord_old hs hS.keysNodup (hs.b_fresh _ (Record.key_mem_of_keyed hS.keyed ?_))
    refine List.mem_flatMap.mpr ⟨_, hf₀, ?_⟩
    unfold Record.faceReading at hit
    obtain ⟨l, hl', hx⟩ := List.mem_flatten.mp hit
    exact List.mem_flatten.mpr ⟨l, List.mem_reverse.mp hl', hx⟩
  refine ⟨fm, hfo, src, its, by rw [hn]; exact hl, h₂, ?_, fun l hl' x hx => ?_⟩
  · have key : ∀ (L : List RItem) (G : List (List Item)), (∀ it ∈ L, (V.visitBase r).itemWord it = r.itemWord it) →
        List.Forall₂ (fun it l => itemsWord r.program l = r.itemWord it) L G →
        List.Forall₂ (fun it l => itemsWord (V.visitBase r).program l = (V.visitBase r).itemWord it) L G := by
      intro L G hL hG
      induction hG with
      | nil => exact .nil
      | cons h _ ih =>
        exact .cons (by rw [hL _ List.mem_cons_self]; exact h) (ih fun it hit => hL it (List.mem_cons_of_mem _ hit))
    exact key _ _ hold hW
  · have hin : x.InProgram r.program := hcon' x (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl', hx⟩))
    exact ⟨hin, item_word_ne hS.wordsNonempty hin⟩

end WBVisitKeys

end SymPlGH.Paper.Section14Record
