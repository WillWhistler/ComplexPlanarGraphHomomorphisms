module

public import SymPlGH.Paper.Section14RecordMoveWBReroot

/-!
# A stack of crossings is one crossing by the concatenated string (Theorem 14.10, clearing)

Clearing the trees of the two vertices of the unshaded bigon moves every crossing of a tree outward through the
equality tensors below it, onto every leg below, where it joins the crossings already there. On the tree of the
diagram a leg then carries a stack of strips (`stackOn`); on the tree of the record it carries one crossing by the
string of the stack, its words concatenated innermost first (`stackWord`), with the first sides of the strips
outermost first (`stackA`) and the second sides innermost first (`stackB`). The two agree: they have the same contour,
the same word and the same values (`agrees_strip_stack`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

theorem dualWord_append' (U V : Word) :
    WordNode.dualWord (U ++ V) = WordNode.dualWord V ++ WordNode.dualWord U := by
  simp [WordNode.dualWord]

/-- The stack of strips of the normal form is the stack of strips of the record's diagram. -/
theorem libStackOn_eq : ∀ (ps : StripStack) (C : CTree), Decision.Even.Open.stackOn ps C = stackOn ps C
  | [], _ => rfl
  | (W, a, b) :: ps, C => by simp only [Decision.Even.Open.stackOn, stackOn, libStackOn_eq ps C]

/-- **Agreeing trees stay agreeing below a strip.** -/
theorem CTree.Agrees.strip {Kt : OpenKit} {s : Bool} {t t' : CTree} (h : CTree.Agrees Kt s t t') (W : Word)
    (a b : List ℕ) : CTree.Agrees Kt s (.strip W a b t) (.strip W a b t') := by
  refine ⟨?_, ?_, fun p _ κ ℓ => ?_⟩
  · simp only [CTree.items, h.1]
  · simp only [CTree.word, h.2.1]
  · simp only [CTree.val]
    exact Finset.sum_congr rfl fun i _ => by rw [h.2.2 i.val i.isLt]

theorem CTree.Agrees.symm {Kt : OpenKit} {s : Bool} {t t' : CTree} (h : CTree.Agrees Kt s t t') :
    CTree.Agrees Kt s t' t :=
  ⟨h.1.symm, h.2.1.symm, fun p hp κ ℓ => (h.2.2 p hp κ ℓ).symm⟩

/-- **Two strips on a leg agree with one strip through the concatenated word**, inner word first. -/
theorem agrees_strip_strip (Kt : OpenKit) (s : Bool) (W₁ W₂ : Word) (a₁ b₁ a₂ b₂ : List ℕ) (c : CTree)
    (la₂ : a₂.length = W₂.length) (lb₂ : b₂.length = W₂.length) :
    CTree.Agrees Kt s (.strip W₁ a₁ b₁ (.strip W₂ a₂ b₂ c)) (.strip (W₂ ++ W₁) (a₁ ++ a₂) (b₂ ++ b₁) c) := by
  refine ⟨?_, ?_, fun p _ κ ℓ => strip_strip_val _ W₁ W₂ a₁ b₁ a₂ b₂ c p κ ℓ la₂ lb₂⟩
  · simp [CTree.items, List.append_assoc]
  · simp [CTree.word, List.append_assoc]

/-- The sides of the one strip of a stack have one leg for each letter of its string. -/
theorem stack_lengths : ∀ ps : StripStack, SidesOK ps →
    (stackA ps).length = (stackWord ps).length ∧ (stackB ps).length = (stackWord ps).length
  | [], _ => by simp [stackA, stackB, stackWord]
  | (W, a, b) :: ps, h => by
    obtain ⟨h₁, h₂⟩ := stack_lengths ps fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h (W, a, b) List.mem_cons_self
    simp only [stackA, stackB, stackWord, List.length_append] at h₁ h₂ hx ⊢
    omega

/-- **A stack of strips agrees with one strip through its string**, the first sides outermost first and the second
sides innermost first, when every side has the length of its word. -/
theorem agrees_strip_stack (Kt : OpenKit) (s : Bool) (c : CTree) :
    ∀ ps : StripStack, ps ≠ [] → SidesOK ps →
      CTree.Agrees Kt s (.strip (stackWord ps) (stackA ps) (stackB ps) c) (stackOn ps c)
  | [], h, _ => absurd rfl h
  | [(W, a, b)], _, _ => by
    simp only [stackWord, stackA, stackB, List.nil_append, List.append_nil, stackOn]
    exact CTree.Agrees.refl Kt s _
  | (W, a, b) :: y :: ps, _, hl => by
    have ih := agrees_strip_stack Kt s c (y :: ps) (List.cons_ne_nil _ _)
      fun z hz => hl z (List.mem_cons_of_mem _ hz)
    obtain ⟨l₁, l₂⟩ := stack_lengths (y :: ps) fun z hz => hl z (List.mem_cons_of_mem _ hz)
    show CTree.Agrees Kt s (.strip (stackWord (y :: ps) ++ W) (a ++ stackA (y :: ps)) (stackB (y :: ps) ++ b) c)
      (.strip W a b (stackOn (y :: ps) c))
    exact (agrees_strip_strip Kt s W _ a b _ _ c l₁ l₂).symm.trans (ih.strip W a b)

/-! ## The program grows backwards -/

theorem backward_snoc {ws : WordProgram} (hB : Backward ws) {n : WordNode ℕ ℕ}
    (hc : ∀ x y, n = .cat x y → x < ws.length ∧ y < ws.length) (hd : ∀ x, n = .dual x → x < ws.length) :
    Backward (ws ++ [n]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases h : i < ws.length
  · rw [List.getElem_append_left h]
    have := hB i h
    split at this <;> simp_all
  · obtain rfl : i = ws.length := by omega
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    rcases n with _ | _ | ⟨x, y⟩ | x
    · trivial
    · trivial
    · exact hc x y rfl
    · exact hd x rfl

theorem backward_snoc_cat {ws : WordProgram} (hB : Backward ws) {x y : ℕ} (hx : x < ws.length)
    (hy : y < ws.length) : Backward (ws ++ [.cat x y]) :=
  backward_snoc hB (fun _ _ h => by cases h; exact ⟨hx, hy⟩) (fun _ h => by cases h)

theorem backward_snoc_dual {ws : WordProgram} (hB : Backward ws) {x : ℕ} (hx : x < ws.length) :
    Backward (ws ++ [.dual x]) :=
  backward_snoc hB (fun _ _ h => by cases h) (fun _ h => by cases h; exact hx)

theorem backward_absorbNodes {ws : WordProgram} (hB : Backward ws) {p z : ℕ} (hp : p < ws.length)
    (hz : z < ws.length) (inv : Bool) : Backward (ws ++ absorbNodes ws p z inv) := by
  have h₁ := backward_snoc_dual hB hp
  have l₁ : (ws ++ [WordNode.dual p]).length = ws.length + 1 := by simp
  cases inv
  · have h₂ := backward_snoc_cat h₁ (x := ws.length) (y := z) (by omega) (by omega)
    have l₂ : (ws ++ [WordNode.dual p] ++ [WordNode.cat ws.length z]).length = ws.length + 2 := by simp
    have h₃ := backward_snoc_cat h₂ (x := ws.length + 1) (y := p) (by omega) (by omega)
    simpa [absorbNodes] using h₃
  · have h₂ := backward_snoc_cat h₁ (x := p) (y := z) (by omega) (by omega)
    have l₂ : (ws ++ [WordNode.dual p] ++ [WordNode.cat p z]).length = ws.length + 2 := by simp
    have h₃ := backward_snoc_cat h₂ (x := ws.length + 1) (y := ws.length) (by omega) (by omega)
    simpa [absorbNodes] using h₃

/-! ## One more crossing below a stack -/

/-- The string of the stack of a leg, read on the program: empty without a stack. -/
def accWord (ws : WordProgram) : Option ℕ → Word
  | none => []
  | some P => ws.word P

/-- **The node of the string of a stack after one more crossing below it**: the crossing by the node `p` (by the
inverse passage when `inv`) is innermost, its string first; a dual is written for the inverse passage, and a
concatenation when the stack was not empty. -/
def pushNode (ws : WordProgram) : Option ℕ → ℕ → Bool → ℕ × WordProgram
  | none, p, false => (p, ws)
  | none, p, true => (ws.length, ws ++ [.dual p])
  | some P, p, false => (ws.length, ws ++ [.cat p P])
  | some P, p, true => (ws.length + 1, ws ++ [.dual p, .cat ws.length P])

theorem pushNode_spec {ws : WordProgram} (hB : Backward ws) (acc : Option ℕ) {p : ℕ} (inv : Bool)
    (hp : p < ws.length) (hacc : ∀ P, acc = some P → P < ws.length) :
    (∃ more, (pushNode ws acc p inv).2 = ws ++ more) ∧ Backward (pushNode ws acc p inv).2 ∧
      (pushNode ws acc p inv).1 < (pushNode ws acc p inv).2.length ∧
      (pushNode ws acc p inv).2.word (pushNode ws acc p inv).1 = crossWord ws p inv ++ accWord ws acc ∧
      (pushNode ws acc p inv).2.length ≤ ws.length + 2 := by
  rcases acc with _ | P <;> cases inv
  · exact ⟨⟨[], by simp [pushNode]⟩, hB, hp, by simp [pushNode, crossWord, accWord], by simp [pushNode]⟩
  · refine ⟨⟨_, rfl⟩, backward_snoc_dual hB hp, by simp [pushNode], ?_, by simp [pushNode]⟩
    simp [pushNode, word_snoc, WordNode.read, crossWord, accWord]
  · have hP := hacc P rfl
    refine ⟨⟨_, rfl⟩, backward_snoc_cat hB hp hP, by simp [pushNode], ?_, by simp [pushNode]⟩
    simp [pushNode, word_snoc, WordNode.read, crossWord, accWord]
  · have hP := hacc P rfl
    have h₁ := backward_snoc_dual hB hp
    have h₂ := backward_snoc_cat h₁ (x := ws.length) (y := P) (by simp) (by simp; omega)
    have e : ws ++ [WordNode.dual p, WordNode.cat ws.length P] = (ws ++ [.dual p]) ++ [.cat ws.length P] := by simp
    refine ⟨⟨_, rfl⟩, by simpa [pushNode] using h₂, by simp [pushNode], ?_, by simp [pushNode]⟩
    have w₁ : (ws ++ [WordNode.dual p]).word ws.length = WordNode.dualWord (ws.word p) := by
      rw [word_snoc]; rfl
    have w₂ : (ws ++ [WordNode.dual p]).word P = ws.word P := WordProgram.word_append ws _ hP
    have w₃ : ((ws ++ [WordNode.dual p]) ++ [WordNode.cat ws.length P]).word (ws ++ [WordNode.dual p]).length =
        (ws ++ [WordNode.dual p]).word ws.length ++ (ws ++ [WordNode.dual p]).word P := by
      rw [word_snoc]; rfl
    have l₁ : (ws ++ [WordNode.dual p]).length = ws.length + 1 := by simp
    simp only [pushNode, e]
    rw [← l₁, w₃, w₁, w₂]
    rfl

/-! ## Clearing a tree: every crossing moved down to the leaves -/

/-- The state of the clearing: the program and the next fresh key. -/
abbrev BState := WordProgram × ℕ

mutual
/-- **A tree of a record cleared below a stack** whose string is the node `acc` (none for no stack): the chains
over its leaves, in contour order. A crossing joins the stack; a corner leaf below a stack gets one crossing by its
string under a fresh key; a readout leaf below a stack absorbs it under a fresh key (a dual and two
concatenations); an empty equality tensor is a chain end of its own. -/
def RTree.bare : Option ℕ → RTree → BState → List RTree × BState
  | none, .equality .nil, s => ([.equality .nil], s)
  | some P, .equality .nil, s => ([.crossing s.2 P false (.equality .nil)], (s.1, s.2 + 1))
  | acc, .equality cs, s => RForest.bare acc cs s
  | acc, .crossing _ p inv c, s =>
    RTree.bare (some (pushNode s.1 acc p inv).1) c ((pushNode s.1 acc p inv).2, s.2)
  | none, .readout key k z d, s => ([.readout key k z d], s)
  | some P, .readout _ k z d, s =>
    ([.readout s.2 k (s.1.length + 2) (d + 1)], (s.1 ++ absorbNodes s.1 P z false, s.2 + 1))
  | none, .corner c, s => ([.corner c], s)
  | some P, .corner c, s => ([.crossing s.2 P false (.corner c)], (s.1, s.2 + 1))

/-- A forest of a record cleared below a stack: the chains of its trees, in order. -/
def RForest.bare : Option ℕ → RForest → BState → List RTree × BState
  | _, .nil, s => ([], s)
  | acc, .cons t rest, s =>
    ((RTree.bare acc t s).1 ++ (RForest.bare acc rest (RTree.bare acc t s).2).1,
      (RForest.bare acc rest (RTree.bare acc t s).2).2)
end

/-! ## The normal form of the diagram at a readout leaf and below a decoder -/

theorem readoutC_eq_stackOn (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ), ∃ qs : StripStack,
      readoutC nm key k Xs start len = stackOn qs (.decoder k (names nm key readSide
        (start + (Xs.map List.length).sum) (len - 2 * (Xs.map List.length).sum)))
  | [], start, len => ⟨[], by simp [readoutC, stackOn]⟩
  | X :: Xs, start, len => by
    obtain ⟨qs, hq⟩ := readoutC_eq_stackOn nm key k Xs (start + X.length) (len - 2 * X.length)
    refine ⟨(X, names nm key readSide start X.length, names nm key readSide (start + (len - X.length)) X.length) :: qs,
      ?_⟩
    simp only [readoutC, stackOn, hq, List.map_cons, List.sum_cons]
    congr 4 <;> omega

/-- **The clearing of a stack of strips over a decoder** is the one chain with the two stacks. -/
theorem pushes_stackOn_decoder {dd : ℕ} {a : List ℕ} :
    ∀ (qs ps : StripStack) {chains : List CTree} {cups : List (Word × List ℕ × List ℕ)},
      Pushes ps (stackOn qs (.decoder dd a)) chains cups → chains = [stackOn (ps ++ qs) (.decoder dd a)] ∧ cups = []
  | [], ps, chains, cups, h => by
    cases h
    exact ⟨by simp [libStackOn_eq], rfl⟩
  | (W, a', b') :: qs, ps, chains, cups, h => by
    cases h with
    | strip _ _ _ _ _ _ _ h' =>
      have := pushes_stackOn_decoder qs _ h'
      simpa using this

end SymPlGH.Paper.Section14Record
