module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleStubCups
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleStubChain
public import SymPlGH.Paper.Section14RecordMoveWBReroot
public import SymPlGH.Paper.Section14RecordDeadCrossValue

/-!
# The items of the target of the box of a closed tree (Lemma 14.40, (R3); Lemma 14.22)

The items of the target of the map of a tree are those of its contour read backwards, each the dual of its entry
(`contourItems`); they read the word of the map (`itemsWord_contourItems`). A script of cups places, at a letter of a
list of items, the two items of a crossing (`ItBuild`); the cups of the removed crossings of a tree build the items of
its map from those of the tree with these crossings removed (`stubItBuild_tree`). A chain of cups on a list of items
related item by item to another, by a relation of items with equal words, follows a script of cups on the other with
related cups (`cupChain_sim`): the two lists are split at the same places.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable (ws : WordProgram)

/-- **The items of the target of the map of a tree**: the entries of its contour backwards, each dualized. -/
def contourItems (t : RTree) : List Item := t.contour.reverse.map fun x => Item.node x.1 (!x.2)

/-- **A script of cups builds a list of items from another**: each cup `(k, p, inv)` puts the two items of the
crossing by `p` at the letter `k`. -/
inductive ItBuild : List Item → List (ℕ × ℕ × Bool) → List Item → Prop
  | nil (A : List Item) : ItBuild A [] A
  | cons {A A' c₁ c₂ : List Item} {k p : ℕ} {inv : Bool} {s : List (ℕ × ℕ × Bool)}
      (h : splitItems ws k A = some (c₁, c₂))
      (h' : ItBuild (c₁ ++ [Item.node p (!inv), Item.node p inv] ++ c₂) s A') : ItBuild A ((k, p, inv) :: s) A'

variable {ws}

/-! ## Splitting lists of items -/

theorem splitItems_append_left : ∀ (A v c₁ c₂ : List Item) (k : ℕ), splitItems ws k A = some (c₁, c₂) →
    splitItems ws k (A ++ v) = some (c₁, c₂ ++ v)
  | [], v, c₁, c₂, k, h => by
    simp only [splitItems] at h
    split_ifs at h with hk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    subst hk
    cases v with
    | nil => simp [splitItems]
    | cons it l => simp [splitItems]
  | it :: l, v, c₁, c₂, k, h => by
    simp only [splitItems] at h
    simp only [List.cons_append, splitItems]
    split_ifs at h ⊢ with hk hw
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
    · obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [splitItems_append_left l v p.1 p.2 _ hp]; rfl

theorem itemsWord_cons_bx (it : Item) (l : List Item) : itemsWord ws (it :: l) = it.word ws ++ itemsWord ws l := by
  simp [itemsWord]

theorem itemsWord_append_bx (a b : List Item) : itemsWord ws (a ++ b) = itemsWord ws a ++ itemsWord ws b := by
  simp [itemsWord]

theorem splitItems_append_right : ∀ (v A c₁ c₂ : List Item) (k : ℕ), (∀ it ∈ v, it.word ws ≠ []) →
    splitItems ws k A = some (c₁, c₂) →
    splitItems ws ((itemsWord ws v).length + k) (v ++ A) = some (v ++ c₁, c₂)
  | [], A, c₁, c₂, k, _, h => by simpa [itemsWord] using h
  | it :: v, A, c₁, c₂, k, hv, h => by
    have hit : (it.word ws).length ≠ 0 := by
      intro h0; exact hv it List.mem_cons_self (List.length_eq_zero_iff.mp h0)
    have ih := splitItems_append_right v A c₁ c₂ k (fun x hx => hv x (List.mem_cons_of_mem _ hx)) h
    rw [itemsWord_cons_bx, List.length_append, List.cons_append]
    simp only [splitItems]
    rw [if_neg (by omega), if_pos (by omega),
      show (it.word ws).length + (itemsWord ws v).length + k - (it.word ws).length = (itemsWord ws v).length + k by omega,
      ih]
    rfl

/-! ## Scripts of cups on lists of items -/

theorem ItBuild.frameLeft (v : List Item) {A A' : List Item} {s : List (ℕ × ℕ × Bool)} (h : ItBuild ws A s A') :
    ItBuild ws (A ++ v) s (A' ++ v) := by
  induction h with
  | nil A => exact .nil _
  | @cons A A' c₁ c₂ k p inv s hs _ ih =>
    refine .cons (splitItems_append_left A v c₁ c₂ k hs) ?_
    simpa [List.append_assoc] using ih

theorem ItBuild.frameRight (v : List Item) (hv : ∀ it ∈ v, it.word ws ≠ []) {A A' : List Item}
    {s : List (ℕ × ℕ × Bool)} (h : ItBuild ws A s A') :
    ItBuild ws (v ++ A) (shiftS (itemsWord ws v).length s) (v ++ A') := by
  induction h with
  | nil A => exact .nil _
  | @cons A A' c₁ c₂ k p inv s hs _ ih =>
    simp only [shiftS, List.map_cons] at ih ⊢
    refine .cons (splitItems_append_right v A c₁ c₂ k hv hs) ?_
    simpa [List.append_assoc] using ih

theorem ItBuild.append {A B C : List Item} {s₁ s₂ : List (ℕ × ℕ × Bool)} (h₁ : ItBuild ws A s₁ B)
    (h₂ : ItBuild ws B s₂ C) : ItBuild ws A (s₁ ++ s₂) C := by
  induction h₁ with
  | nil A => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

theorem ItBuild.frameCross (a b : Item) (ha : a.word ws ≠ []) {A A' : List Item} {s : List (ℕ × ℕ × Bool)}
    (h : ItBuild ws A s A') :
    ItBuild ws (a :: A ++ [b]) (shiftS (a.word ws).length s) (a :: A' ++ [b]) := by
  have h₁ := (h.frameLeft [b]).frameRight [a] (fun it hit => by
    rw [List.mem_singleton] at hit; subst hit; exact ha)
  simpa [itemsWord] using h₁

/-! ## The items of the map of a tree -/

theorem word_node_not (p : ℕ) (inv : Bool) :
    (Item.node p (!inv)).word ws = WordNode.dualWord (crossWord ws p inv) := by
  cases inv <;> simp [Item.word, crossWord, dualWord_dualWord]

theorem word_node_self (p : ℕ) (inv : Bool) : (Item.node p inv).word ws = crossWord ws p inv := by
  cases inv <;> simp [Item.word, crossWord]

theorem contourItems_crossing (key p : ℕ) (inv : Bool) (c : RTree) :
    contourItems (.crossing key p inv c) = Item.node p (!inv) :: contourItems c ++ [Item.node p inv] := by
  simp [contourItems, RTree.contour]

theorem contourItems_cons (t : RTree) (rest : RForest) :
    contourItems (.equality (.cons t rest)) = contourItems (.equality rest) ++ contourItems t := by
  simp [contourItems, RTree.contour, RForest.contour]

mutual
/-- **The items of the target of the map of a tree read the word of its map.** -/
theorem itemsWord_contourItems : ∀ t : RTree, itemsWord ws (contourItems t) = mapTreeWord ws t
  | .equality cs => itemsWord_contourItemsF cs
  | .crossing key p inv c => by
    have ih := itemsWord_contourItems c
    unfold itemsWord at ih ⊢
    rw [contourItems_crossing]
    simp only [List.cons_append, List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil, ih,
      word_node_self, mapTreeWord, List.append_assoc, crossWord_not]
  | .readout _ _ p _ => by simp [contourItems, RTree.contour, itemsWord, Item.word, mapTreeWord]
  | .corner _ => by simp [contourItems, RTree.contour, itemsWord, mapTreeWord]

theorem itemsWord_contourItemsF : ∀ cs : RForest,
    itemsWord ws (contourItems (.equality cs)) = mapForestWord ws cs
  | .nil => by simp [contourItems, RTree.contour, RForest.contour, itemsWord, mapForestWord]
  | .cons t rest => by
    rw [contourItems_cons, itemsWord_append_bx, itemsWord_contourItemsF rest, itemsWord_contourItems t]
    simp [mapForestWord]
end

mutual
theorem RTree.contour_clearStubs_leafless : ∀ t : RTree, t.leaves = 0 → t.clearStubs.contour = []
  | .equality cs, h => RForest.contour_clearStubs_leafless cs h
  | .crossing _ _ _ c, h => by
    have hc : c.leaves = 0 := h
    simp [RTree.clearStubs, hc, RTree.contour, RForest.contour]
  | .readout _ _ _ _, h => absurd h (by simp [RTree.leaves])
  | .corner _, h => absurd h (by simp [RTree.leaves])

theorem RForest.contour_clearStubs_leafless : ∀ cs : RForest, cs.leaves = 0 →
    (RTree.equality cs.clearStubs).contour = []
  | .nil, _ => rfl
  | .cons t rest, h => by
    obtain ⟨h₁, h₂⟩ := RForest.leaves_cons_eq_zero h
    have e₁ := RTree.contour_clearStubs_leafless t h₁
    have e₂ := RForest.contour_clearStubs_leafless rest h₂
    simp only [RForest.clearStubs, RTree.contour, RForest.contour] at e₂ ⊢
    rw [e₁, e₂]; rfl
end

mutual
/-- **The cups of the removed crossings of a tree build the items of its map** from those of the tree with these
crossings removed, when the nodes of its contour have nonempty strings. -/
theorem stubItBuild_tree : ∀ t : RTree, (∀ x ∈ t.contour, ws.word x.1 ≠ []) →
    ItBuild ws (contourItems t.clearStubs) (stubScript ws t) (contourItems t)
  | .equality cs, h => stubItBuild_forest cs h
  | .crossing key p inv c, h => by
    have hp : ws.word p ≠ [] := h (p, !inv) (by simp [RTree.contour])
    have hc : ∀ x ∈ c.contour, ws.word x.1 ≠ [] := fun x hx => h x (by simp [RTree.contour, hx])
    have ih := stubItBuild_tree c hc
    have ha : (Item.node p (!inv)).word ws ≠ [] := by
      rw [word_node_not]; intro he
      apply hp
      have := congrArg List.length he
      cases inv <;> simp [crossWord, length_dualWord] at this <;> first | exact this | exact List.length_eq_zero_iff.mp this
    have hf := ih.frameCross (Item.node p (!inv)) (Item.node p inv) ha
    have hlen : ((Item.node p (!inv)).word ws).length = (crossWord ws p inv).length := by
      rw [word_node_not, length_dualWord]
    rw [hlen] at hf
    by_cases hl : c.leaves = 0
    · have hcl : contourItems c.clearStubs = [] := by
        simp [contourItems, RTree.contour_clearStubs_leafless c hl]
      rw [hcl] at hf
      simp only [RTree.clearStubs, hl, ↓reduceIte, stubScript, List.singleton_append]
      rw [contourItems_crossing]
      refine .cons (c₁ := []) (c₂ := []) (by simp [contourItems, RTree.contour, RForest.contour, splitItems]) ?_
      simpa using hf
    · simp only [RTree.clearStubs, hl, ↓reduceIte, stubScript, List.nil_append]
      rw [contourItems_crossing, contourItems_crossing]
      exact hf
  | .readout _ _ _ _, _ => .nil _
  | .corner _, _ => .nil _

theorem stubItBuild_forest : ∀ cs : RForest, (∀ x ∈ (RTree.equality cs).contour, ws.word x.1 ≠ []) →
    ItBuild ws (contourItems (RTree.equality cs.clearStubs)) (stubScriptF ws cs) (contourItems (RTree.equality cs))
  | .nil, _ => .nil _
  | .cons t rest, h => by
    have hT : ∀ x ∈ t.contour, ws.word x.1 ≠ [] := fun x hx => h x (by simp [RTree.contour, RForest.contour, hx])
    have hR : ∀ x ∈ (RTree.equality rest).contour, ws.word x.1 ≠ [] := fun x hx =>
      h x (by simp only [RTree.contour, RForest.contour] at hx ⊢; exact List.mem_append_right _ hx)
    have ihT := stubItBuild_tree t hT
    have ihR := stubItBuild_forest rest hR
    have hv : ∀ it ∈ contourItems (RTree.equality rest), it.word ws ≠ [] := by
      intro it hit
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
      have hx' := hR x (List.mem_reverse.mp hx)
      intro he; apply hx'
      have := congrArg List.length he
      cases hb : x.2 <;> simp [hb, Item.word, length_dualWord] at this <;> first | exact this | exact List.length_eq_zero_iff.mp this
    have h₁ := ihR.frameLeft (contourItems t.clearStubs)
    have h₂ := ihT.frameRight (contourItems (RTree.equality rest)) hv
    rw [itemsWord_contourItemsF] at h₂
    have h₃ := h₁.append h₂
    have e₁ : contourItems (RTree.equality (RForest.cons t rest).clearStubs) =
        contourItems (RTree.equality rest.clearStubs) ++ contourItems t.clearStubs := by
      simp only [RForest.clearStubs]; exact contourItems_cons _ _
    rw [e₁, contourItems_cons]
    simpa [stubScriptF] using h₃
end

/-! ## Chains of cups on related lists of items -/

variable {P : PlusData} {Cat : PlusCatalogue P}

theorem splitItems_forall₂ {Sim : Item → Item → Prop} (hw : ∀ a b, Sim a b → a.word ws = b.word ws) :
    ∀ {A B : List Item}, List.Forall₂ Sim A B → ∀ (k : ℕ) {a₁ a₂ : List Item},
      splitItems ws k A = some (a₁, a₂) → ∃ b₁ b₂, splitItems ws k B = some (b₁, b₂) ∧
        List.Forall₂ Sim a₁ b₁ ∧ List.Forall₂ Sim a₂ b₂
  | _, _, .nil, k, a₁, a₂, h => by
      simp only [splitItems] at h
      split_ifs at h with hk
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], [], by simp [splitItems, hk], .nil, .nil⟩
  | a :: A, b :: B, .cons hab hAB, k, a₁, a₂, h => by
    have e := hw a b hab
    simp only [splitItems] at h ⊢
    rw [← e]
    split_ifs at h ⊢ with hk hl
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], b :: B, rfl, .nil, .cons hab hAB⟩
    · obtain ⟨p, hp, ep⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at ep
      obtain ⟨rfl, rfl⟩ := ep
      obtain ⟨b₁, b₂, hb, h₁, h₂⟩ := splitItems_forall₂ hw hAB _ hp
      exact ⟨b :: b₁, b₂, by rw [hb]; rfl, .cons hab h₁, h₂⟩

/-- **A chain of cups follows a script of cups on a related list of items** (see the head of the file). -/
theorem cupChain_sim {Sim : Item → Item → Prop} (hw : ∀ a b, Sim a b → a.word ws = b.word ws) :
    ∀ {l : List (ℕ × ℕ)} {X Y : CExpr P.R.signature × List Item}, CupChainE Cat ws l X Y →
      ∀ {s : List (ℕ × ℕ × Bool)} {B B' : List Item},
      List.Forall₂ (fun (a : ℕ × ℕ) (b : ℕ × ℕ × Bool) => a.1 = b.1 ∧
        Sim (Item.node a.2 false) (Item.node b.2.1 (!b.2.2)) ∧ Sim (Item.node a.2 true) (Item.node b.2.1 b.2.2)) l s →
      List.Forall₂ Sim X.2 B → ItBuild ws B s B' → List.Forall₂ Sim Y.2 B' := by
  intro l X Y hc
  induction hc with
  | nil a =>
    intro s B B' hf hAB hb
    cases hf
    cases hb
    exact hAB
  | @cons x t c₁ c₂ k q l b hsp _ ih =>
    intro s B B' hf hAB hb
    cases hf with
    | cons hh hf' =>
      obtain ⟨hk, hs0, hs1⟩ := hh
      cases hb with
      | cons hsB hb' =>
        obtain ⟨b₁, b₂, hb₁, h₁, h₂⟩ := splitItems_forall₂ hw hAB k hsp
        simp only at hk
        subst hk
        rw [hb₁] at hsB
        simp only [Option.some.injEq, Prod.mk.injEq] at hsB
        obtain ⟨rfl, rfl⟩ := hsB
        exact ih hf' (List.rel_append (List.rel_append h₁ (.cons hs0 (.cons hs1 .nil))) h₂) hb'

end SymPlGH.Paper.Section14Record
