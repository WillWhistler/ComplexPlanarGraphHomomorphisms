module

public import SymPlGH.Paper.Section14RecordMoveWLPRunInvBeyond
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvNodes

/-!
# The items at the legs of the contents after the move at an unshaded doubled leaf (proof of Lemma 14.23)

The items of the readings refer to the program (`allItems_node_lt`): they are items of the trees, which refer to the
program. So when the program and the expressions are extended, a content keeps its items and their lengths
(`contentItems_extend`), and the letters of a reading are those of the items at the legs of its content
(`itemsWord_flatten_length_wlp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {letters : List ℕ} {r r' : Record}

mutual
theorem RTree.node_lt_of_ritems {b : ℕ} : ∀ (t : RTree), t.NodesBelow b → ∀ it ∈ t.ritems, it.node < b
  | .equality cs, h, it, hit => RForest.node_lt_of_ritems cs h it hit
  | .crossing key p inv c, h, it, hit => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · exact h.1
    · exact RTree.node_lt_of_ritems c h.2 it hit
    · exact h.1
  | .readout key k p dd, h, it, hit => by
    simp only [RTree.ritems, List.mem_singleton] at hit
    subst hit; exact h
  | .corner _, _, it, hit => by simp [RTree.ritems] at hit

theorem RForest.node_lt_of_ritems {b : ℕ} : ∀ (cs : RForest), cs.NodesBelow b → ∀ it ∈ cs.ritems, it.node < b
  | .nil, _, it, hit => by simp [RForest.ritems] at hit
  | .cons t rest, h, it, hit => by
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · exact RTree.node_lt_of_ritems t h.1 it hit
    · exact RForest.node_lt_of_ritems rest h.2 it hit
end

/-- **The items of the readings refer to the program.** -/
theorem allItems_node_lt (hI : StageInv K letters r) : ∀ it ∈ r.allItems, it.node < r.program.length := by
  intro it hit
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit)
  exact RTree.node_lt_of_ritems t (hI.treesBelow t ht) it hit'

theorem mem_allItems_of_face {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {it : RItem}
    (hit : it ∈ Record.faceReading f) : it ∈ r.allItems := by
  unfold Record.faceReading at hit
  exact List.mem_flatMap.mpr ⟨f, hf, (flatten_reverse_perm _).subset hit⟩

/-- A node with items is a node of the expressions. -/
theorem exprLegs_lt_of_some {K : RecordKit} {r : Record} {i : ℕ} {x : List Item × List Item}
    (h : r.exprLegs K i = some x) : i < r.exprs.length := by
  by_contra hi
  unfold Record.exprLegs at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [legsFrom_eq, length_foldApp]; omega)] at h
  cases h

/-- **The letters of a reading** are those of the items at the legs of its content. -/
theorem itemsWord_flatten_length_wlp (ws : WordProgram) :
    ∀ {rd : List RItem} {its : List (List Item)},
      List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord ws l).length = (ws.word it.node).length) rd its →
        (itemsWord ws its.flatten).length = itemsLetters ws rd
  | [], [], List.Forall₂.nil => rfl
  | it :: rd, l :: its, List.Forall₂.cons h hs => by
    rw [List.flatten_cons, length_itemsWord_append, h, itemsWord_flatten_length_wlp ws hs]
    simp [itemsLetters]

theorem itemsLetters_append' (ws : WordProgram) (l₁ l₂ : List RItem) :
    itemsLetters ws (l₁ ++ l₂) = itemsLetters ws l₁ + itemsLetters ws l₂ := by
  simp [itemsLetters]

/-- The letters of items of the program do not change when nodes are appended. -/
theorem itemsLetters_append_program (ws more : WordProgram) (l : List RItem) (h : ∀ it ∈ l, it.node < ws.length) :
    itemsLetters (ws ++ more) l = itemsLetters ws l := by
  unfold itemsLetters
  congr 1
  exact List.map_congr_left fun it hit => by rw [WordProgram.word_append ws more (h it hit)]

theorem forall₂_imp_of_mem {α β : Type} {P Q : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, (∀ a b, a ∈ l₁ → b ∈ l₂ → P a b → Q a b) → List.Forall₂ P l₁ l₂ →
      List.Forall₂ Q l₁ l₂
  | [], [], _, List.Forall₂.nil => List.Forall₂.nil
  | a :: _, b :: _, h, List.Forall₂.cons hab hs =>
    List.Forall₂.cons (h a b List.mem_cons_self List.mem_cons_self hab)
      (forall₂_imp_of_mem (fun x y hx hy => h x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)) hs)

/-- **A content keeps its items** when the program and the expressions are extended. -/
theorem contentItems_extend (hI : StageInv K letters r) (hK : K.DetachedLocal) (h : r.Extends r')
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    ∃ its : List (List Item), r'.exprLegs K f.2.2 = some ([], its.flatten) ∧
      List.Forall₂ (fun (it : RItem) (l : List Item) =>
        (itemsWord r'.program l).length = (r'.program.word it.node).length) (Record.faceReading f) its := by
  have hO : OldExprs K r := ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩
  obtain ⟨its, hl, hfa⟩ := hI.contentItems f hf
  have hlt := exprLegs_lt_of_some hl
  refine ⟨its, ?_, ?_⟩
  · rw [exprLegs_extend hO.detached h hO.backward hO.below (itemsOn_of_wellTyped hO.typed) _ hlt, hl]
  · obtain ⟨more, hm⟩ := h.program
    have hon := itemsOn_of_wellTyped hO.typed _ _ hl
    rw [hm]
    refine forall₂_imp_of_mem (fun it l hit hl' e => ?_) hfa
    have hl'' : ∀ x ∈ l, x.InProgram r.program := fun x hx =>
      hon x (List.mem_append_right _ (List.mem_flatten.mpr ⟨l, hl', hx⟩))
    rw [itemsWord_append_prog _ _ _ hl'', e,
      WordProgram.word_append _ _ (allItems_node_lt hI it (mem_allItems_of_face hf hit))]

/-- **The items at the legs of a content split by the blocks of its reading** `R₂ S F rest R₁`, and the content with
`F` replaced by new items `N` (with items `J`) has the items of `R₂ S N rest R₁`. -/
theorem forall₂_blocks {α β : Type} {P : α → β → Prop} {R₂ S F rest R₁ N : List α} {its J : List β}
    (h : List.Forall₂ P (R₂ ++ S ++ F ++ rest ++ R₁) its) (hJ : List.Forall₂ P N J) :
    ∃ I₂ IS IF Ir I₁, its = I₂ ++ IS ++ IF ++ Ir ++ I₁ ∧ List.Forall₂ P (R₂ ++ S) (I₂ ++ IS) ∧
      List.Forall₂ P F IF ∧ List.Forall₂ P (rest ++ R₁) (Ir ++ I₁) ∧
      List.Forall₂ P (R₂ ++ S ++ N ++ rest ++ R₁) (I₂ ++ IS ++ J ++ Ir ++ I₁) := by
  obtain ⟨m₁, I₁, rfl, h₁, hI₁⟩ := forall₂_append_left_split _ _ _ h
  obtain ⟨m₂, Ir, rfl, h₂, hIr⟩ := forall₂_append_left_split _ _ _ h₁
  obtain ⟨m₃, IF, rfl, h₃, hIF⟩ := forall₂_append_left_split _ _ _ h₂
  obtain ⟨I₂, IS, rfl, h₄, hIS⟩ := forall₂_append_left_split _ _ _ h₃
  exact ⟨I₂, IS, IF, Ir, I₁, rfl, List.rel_append h₄ hIS, hIF, List.rel_append hIr hI₁,
    List.rel_append (List.rel_append (List.rel_append (List.rel_append h₄ hIS) hJ) hIr) hI₁⟩

end SymPlGH.Paper.Section14Record
