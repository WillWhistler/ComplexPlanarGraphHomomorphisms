module

public import SymPlGH.Paper.Section14RecordStepInterface
public import SymPlGH.Paper.Section14RecordEntrance

/-!
# Expressions written from trees, and a program of leaves and duals: the invariants of the run (Lemma 14.23)

The expressions of the record of `D₀` are written from expression trees (`ETree.emit`), every node after the nodes
it refers to. We prove for such lists:

* written from a tree whose leaves refer to nothing, the nodes refer to earlier nodes of the tree only, each at most
  once, and to none outside the tree; the root is referred to by none of them (`ETree.backR_emit`,
  `ETree.refs_emit`);
* the value and the items of every node written from a tree are those of a subtree, computed on the tree
  (`ETree.scan_emit`, `ETree.evalT`);
* a tree of fixed tensors on no source, cups, rotations, juxtapositions, closings and fixed scalars, whose rotations
  and closings cut the items of their arguments at item boundaries and whose closings close the string of a node
  against its dual, has at every subtree its items, with the empty source and the words of its value
  (`ETree.legsOK_subs`);
* a program of leaves and of duals of earlier nodes refers backwards, and each of its nodes has a string of one
  letter (`backward_of_leaves`, `length_word_of_leaves`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner

/-! ## Lists written node after node -/

/-- **A list written node after node**, each value computed from the values of the earlier nodes (the default off
the list). -/
def scanFrom {α β : Type} (step : β → (ℕ → α) → α) (d : α) : List α → List β → List α
  | acc, [] => acc
  | acc, e :: rest => scanFrom step d (acc ++ [step e fun j => acc.getD j d]) rest

section Scan

variable {α β : Type} (step : β → (ℕ → α) → α) (d : α)

theorem scanFrom_append : ∀ (acc : List α) (a b : List β),
    scanFrom step d acc (a ++ b) = scanFrom step d (scanFrom step d acc a) b
  | _, [], _ => rfl
  | acc, e :: a, b => scanFrom_append _ a b

theorem scanFrom_prefix : ∀ (acc : List α) (es : List β), ∃ more, scanFrom step d acc es = acc ++ more
  | acc, [] => ⟨[], by simp [scanFrom]⟩
  | acc, e :: rest => by
    obtain ⟨more, h⟩ := scanFrom_prefix (acc ++ [step e fun j => acc.getD j d]) rest
    exact ⟨(step e fun j => acc.getD j d) :: more, by rw [scanFrom, h]; simp⟩

theorem length_scanFrom : ∀ (acc : List α) (es : List β), (scanFrom step d acc es).length = acc.length + es.length
  | acc, [] => by simp [scanFrom]
  | acc, e :: rest => by
    rw [scanFrom, length_scanFrom]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- **The value at the address of a node**: the step of the node on the values of the nodes before it. -/
theorem scanFrom_getD : ∀ (acc : List α) (es : List β) (i : ℕ) (h : i < es.length),
    (scanFrom step d acc es).getD (acc.length + i) d = step es[i] (fun j => (scanFrom step d acc (es.take i)).getD j d)
  | acc, [], i, h => by simp at h
  | acc, e :: rest, 0, _ => by
    obtain ⟨more, hm⟩ := scanFrom_prefix step d (acc ++ [step e fun j => acc.getD j d]) rest
    rw [scanFrom, hm]
    simp [scanFrom]
  | acc, e :: rest, i + 1, h => by
    have h' : i < rest.length := by simpa using h
    have := scanFrom_getD (acc ++ [step e fun j => acc.getD j d]) rest i h'
    rw [List.length_append, List.length_singleton] at this
    rw [scanFrom, show acc.length + (i + 1) = acc.length + 1 + i by omega, this]
    rfl

/-- The values of the earlier nodes, read on the whole list. -/
theorem scanFrom_take_getD (es : List β) (i j : ℕ) (hj : j < i) (hi : i ≤ es.length) :
    (scanFrom step d [] (es.take i)).getD j d = (scanFrom step d [] es).getD j d := by
  conv_rhs => rw [← List.take_append_drop i es, scanFrom_append]
  obtain ⟨more, hm⟩ := scanFrom_prefix step d (scanFrom step d [] (es.take i)) (es.drop i)
  rw [hm]
  have hl : j < (scanFrom step d [] (es.take i)).length := by
    rw [length_scanFrom, List.length_take, List.length_nil]
    omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]

/-- **The value at an address** of a list written from the empty list: the step of its node on the values of the
nodes before it. -/
theorem scanFrom_nil_getD (es : List β) (i : ℕ) (h : i < es.length) :
    (scanFrom step d [] es).getD i d =
      step es[i] (fun j => (scanFrom step d [] (es.take i)).getD j d) := by
  simpa using scanFrom_getD step d [] es i h

end Scan

theorem valuesFrom_eq_scan (K : RecordKit) (ws : WordProgram) : ∀ (acc : List NVal) (es : List ENode),
    valuesFrom K ws acc es = scanFrom (fun e env => e.value K ws env) NVal.unit acc es
  | _, [] => rfl
  | acc, e :: rest => valuesFrom_eq_scan K ws _ rest

theorem legsFrom_eq_scan (K : RecordKit) (ws : WordProgram) : ∀ (acc : List (Option (List Item × List Item)))
    (es : List ENode), legsFrom K ws acc es = scanFrom (fun e env => e.legs K ws env) none acc es
  | _, [] => rfl
  | acc, e :: rest => legsFrom_eq_scan K ws _ rest

/-! ## Referring backwards, from an address -/

/-- **A list of nodes written from the address `s` refers to earlier nodes only.** -/
def BackR : ℕ → List ENode → Prop
  | _, [] => True
  | s, e :: es => (∀ c ∈ e.refs, c < s) ∧ BackR (s + 1) es

theorem backR_append : ∀ (s : ℕ) (a b : List ENode), BackR s (a ++ b) ↔ BackR s a ∧ BackR (s + a.length) b
  | s, [], b => by simp [BackR]
  | s, e :: a, b => by
    simp only [List.cons_append, BackR, backR_append (s + 1) a b, List.length_cons]
    rw [show s + 1 + a.length = s + (a.length + 1) by omega]
    tauto

theorem backR_iff : ∀ (s : ℕ) (es : List ENode),
    BackR s es ↔ ∀ (i : ℕ) (h : i < es.length), ∀ c ∈ (es[i]).refs, c < s + i
  | s, [] => by simp [BackR]
  | s, e :: es => by
    simp only [BackR, backR_iff (s + 1) es]
    constructor
    · rintro ⟨h0, h1⟩ i hi c hc
      cases i with
      | zero => simpa using h0 c hc
      | succ i =>
        have := h1 i (by simpa using hi) c (by simpa using hc)
        omega
    · intro h
      refine ⟨fun c hc => by simpa using h 0 (by simp) c (by simpa using hc), fun i hi c hc => ?_⟩
      have := h (i + 1) (by simpa using hi) c (by simpa using hc)
      omega

/-! ## Cuts of lists of items -/

/-- **A cut of a list of items** after `n` letters splits the list, and its first part has `n` letters. -/
theorem splitItems_parts (ws : WordProgram) : ∀ (n : ℕ) (l : List Item) (c : List Item × List Item),
    splitItems ws n l = some c → c.1 ++ c.2 = l ∧ (itemsWord ws c.1).length = n
  | n, [], c, h => by
    unfold splitItems at h
    split_ifs at h with hn
    cases h
    exact ⟨rfl, by simp [itemsWord, hn]⟩
  | n, it :: l, c, h => by
    unfold splitItems at h
    split_ifs at h with h0 h1
    · cases h; exact ⟨rfl, by simp [itemsWord, h0]⟩
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨e1, e2⟩ := splitItems_parts ws _ l p hp
      refine ⟨by simp [e1], ?_⟩
      simp only [itemsWord, List.flatMap_cons, List.length_append] at e2 ⊢
      rw [e2]
      omega

theorem entranceItemsWord_append (ws : WordProgram) (a b : List Item) :
    itemsWord ws (a ++ b) = itemsWord ws a ++ itemsWord ws b := by
  simp [itemsWord]

theorem itemsWord_nodes (ws : WordProgram) (s : List ℕ) :
    itemsWord ws (s.map (Item.node · false)) = legWord ws s := by
  simp [itemsWord, legWord, List.flatMap_map, Item.word]

/-! ## The rules of the items -/

/-- **A node with its items**: the empty source, a target of items in the program whose words are the target of its
value. -/
def LegsOK (ws : WordProgram) (l : Option (List Item × List Item)) (v : NVal) : Prop :=
  ∃ tgt, l = some ([], tgt) ∧ v.src = [] ∧ itemsWord ws tgt = v.tgt ∧ ∀ it ∈ tgt, it.InProgram ws

section Rules

variable (K : RecordKit) (ws : WordProgram) (envL : ℕ → Option (List Item × List Item)) (envV : ℕ → NVal)

theorem legsOK_fixed (t : ℕ) (g : List ℕ) (hg : ∀ p ∈ g, p < ws.length) :
    LegsOK ws ((ENode.fixed t [] g).legs K ws envL) ((ENode.fixed t [] g).value K ws envV) :=
  ⟨g.map (Item.node · false), rfl, rfl, itemsWord_nodes _ _, fun it hit => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit; exact hg p hp⟩

theorem legsOK_cup (p : ℕ) (hp : p < ws.length) :
    LegsOK ws ((ENode.cup p).legs K ws envL) ((ENode.cup p).value K ws envV) :=
  ⟨[Item.node p false, Item.node p true], rfl, rfl, by simp [itemsWord, Item.word, ENode.value, NVal.cupOf],
    fun it hit => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> exact hp⟩

theorem legsOK_juxt (a b : ℕ) (ha : LegsOK ws (envL a) (envV a)) (hb : LegsOK ws (envL b) (envV b)) :
    LegsOK ws ((ENode.juxt a b).legs K ws envL) ((ENode.juxt a b).value K ws envV) := by
  obtain ⟨ta, ea, sa, wa, pa⟩ := ha
  obtain ⟨tb, eb, sb, wb, pb⟩ := hb
  refine ⟨ta ++ tb, ?_, ?_, ?_, ?_⟩
  · simp [ENode.legs, ea, eb]
  · simp only [ENode.value, NVal.tensor, sa, sb, List.append_nil]
  · simp only [ENode.value, NVal.tensor]; rw [entranceItemsWord_append, wa, wb]
  · intro it hit
    rcases List.mem_append.mp hit with h | h
    · exact pa it h
    · exact pb it h

theorem legsOK_scalar (c a : ℕ) (ha : LegsOK ws (envL a) (envV a)) :
    LegsOK ws ((ENode.scalar c a).legs K ws envL) ((ENode.scalar c a).value K ws envV) := by
  obtain ⟨ta, ea, sa, wa, pa⟩ := ha
  exact ⟨ta, ea, sa, wa, pa⟩

theorem legsOK_rotate (a k : ℕ) (ha : LegsOK ws (envL a) (envV a))
    (hs : ∀ x, envL a = some x → (splitItems ws k x.2).isSome) :
    LegsOK ws ((ENode.rotate a k).legs K ws envL) ((ENode.rotate a k).value K ws envV) := by
  obtain ⟨ta, ea, sa, wa, pa⟩ := ha
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hs _ ea)
  obtain ⟨c1, c2⟩ := splitItems_parts ws k ta c hc
  refine ⟨c.2 ++ c.1, ?_, ?_, ?_, ?_⟩
  · simp [ENode.legs, ea, hc]
  · simp only [ENode.value, NVal.rotateOut]; exact sa
  · simp only [ENode.value, NVal.rotateOut]
    rw [← wa, ← c1, entranceItemsWord_append, entranceItemsWord_append, List.drop_left' c2, List.take_left' c2]
  · intro it hit
    apply pa
    rw [← c1]
    rcases List.mem_append.mp hit with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h

/-- The cuts of a closing: at letter `j`, then after the string of the node `p` and its dual, which follows it. -/
def CloseCuts (j p : ℕ) (l : List Item) : Prop :=
  ∃ c, splitItems ws j l = some c ∧ ∃ d, splitItems ws (2 * (ws.word p).length) c.2 = some d ∧
    itemsWord ws d.1 = ws.word p ++ WordNode.dualWord (ws.word p)

theorem legsOK_close (a j p : ℕ) (ha : LegsOK ws (envL a) (envV a))
    (hs : ∀ x, envL a = some x → CloseCuts ws j p x.2) :
    LegsOK ws ((ENode.close a j p).legs K ws envL) ((ENode.close a j p).value K ws envV) := by
  obtain ⟨ta, ea, sa, wa, pa⟩ := ha
  obtain ⟨c, hc, d, hd, hw⟩ := hs _ ea
  obtain ⟨c1, c2⟩ := splitItems_parts ws j ta c hc
  obtain ⟨d1, d2⟩ := splitItems_parts ws _ c.2 d hd
  refine ⟨c.1 ++ d.2, ?_, ?_, ?_, ?_⟩
  · simp [ENode.legs, ea, hc, hd, hw]
  · simp only [ENode.value, NVal.closeOut]; exact sa
  · simp only [ENode.value, NVal.closeOut]
    rw [← wa, ← c1, ← d1, entranceItemsWord_append, entranceItemsWord_append, entranceItemsWord_append,
      List.take_left' c2, ← List.append_assoc, List.drop_left' (by rw [List.length_append, c2, d2])]
  · intro it hit
    apply pa
    rw [← c1, ← d1]
    rcases List.mem_append.mp hit with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_right _ h)

end Rules

/-! ## Expression trees -/

/-- The nodes of the leaves of an expression tree. -/
def ETree.leafNodes : ETree → List ENode
  | .node e => [e]
  | .rot t _ => t.leafNodes
  | .juxt a b => a.leafNodes ++ b.leafNodes
  | .close t _ _ => t.leafNodes
  | .scalar _ t => t.leafNodes

/-- The nodes of the program at which an expression tree closes. -/
def ETree.closeNodes : ETree → List ℕ
  | .node _ => []
  | .rot t _ => t.closeNodes
  | .juxt a b => a.closeNodes ++ b.closeNodes
  | .close t _ p => p :: t.closeNodes
  | .scalar _ t => t.closeNodes

theorem ETree.one_le_size : ∀ t : ETree, 1 ≤ t.size
  | .node _ => le_refl _
  | .rot _ _ => by simp [ETree.size]
  | .juxt _ _ => by simp [ETree.size]
  | .close _ _ _ => by simp [ETree.size]
  | .scalar _ _ => by simp [ETree.size]

/-- **The root of an expression tree is its last node.** -/
theorem ETree.root_emit : ∀ (t : ETree) (base : ℕ), (t.emit base).2 + 1 = base + t.size
  | .node _, _ => rfl
  | .rot t _, base => by
    simp only [ETree.emit, ETree.size, ETree.length_emit]; omega
  | .juxt a b, base => by
    simp only [ETree.emit, ETree.size, ETree.length_emit]; omega
  | .close t _ _, base => by
    simp only [ETree.emit, ETree.size, ETree.length_emit]; omega
  | .scalar _ t, base => by
    simp only [ETree.emit, ETree.size, ETree.length_emit]; omega

/-- **The nodes written from a tree**: those of its leaves, rotations, juxtapositions, closings at its closing nodes
and fixed scalars. -/
theorem ETree.mem_emit : ∀ (t : ETree) (base : ℕ) (e : ENode), e ∈ (t.emit base).1 →
    e ∈ t.leafNodes ∨ (∃ a k, e = .rotate a k) ∨ (∃ a b, e = .juxt a b) ∨
      (∃ a i p, e = .close a i p ∧ p ∈ t.closeNodes) ∨ ∃ c a, e = .scalar c a
  | .node e', _, e, h => by
    simp only [ETree.emit, List.mem_singleton] at h; subst h; exact Or.inl (by simp [ETree.leafNodes])
  | .rot t k, base, e, h => by
    simp only [ETree.emit, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases ETree.mem_emit t base e h with h | h | h | ⟨a, i, p, h1, h2⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, i, p, h1, h2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  | .juxt a b, base, e, h => by
    simp only [ETree.emit, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | rfl
    · rcases ETree.mem_emit a base e h with h | h | h | ⟨a', i, p, h1, h2⟩ | h
      · exact Or.inl (List.mem_append_left _ h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a', i, p, h1, List.mem_append_left _ h2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rcases ETree.mem_emit b _ e h with h | h | h | ⟨a', i, p, h1, h2⟩ | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a', i, p, h1, List.mem_append_right _ h2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
  | .close t j q, base, e, h => by
    simp only [ETree.emit, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases ETree.mem_emit t base e h with h | h | h | ⟨a, i, p, h1, h2⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, i, p, h1, List.mem_cons_of_mem _ h2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, List.mem_cons_self⟩)))
  | .scalar c t, base, e, h => by
    simp only [ETree.emit, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · rcases ETree.mem_emit t base e h with h | h | h | ⟨a, i, p, h1, h2⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, i, p, h1, h2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)))

/-- The leaves of a tree refer to no node. -/
def ETree.LeavesPlain (t : ETree) : Prop := ∀ e ∈ t.leafNodes, e.refs = []

theorem ETree.LeavesPlain.juxt_left {a b : ETree} (h : (ETree.juxt a b).LeavesPlain) : a.LeavesPlain :=
  fun e he => h e (List.mem_append_left _ he)

theorem ETree.LeavesPlain.juxt_right {a b : ETree} (h : (ETree.juxt a b).LeavesPlain) : b.LeavesPlain :=
  fun e he => h e (List.mem_append_right _ he)

/-- **The nodes written from a tree with plain leaves refer to earlier nodes only.** -/
theorem ETree.backR_emit : ∀ (t : ETree) (base : ℕ), t.LeavesPlain → BackR base (t.emit base).1
  | .node e, _, h => ⟨by rw [h e (by simp [ETree.leafNodes])]; simp, trivial⟩
  | .rot t k, base, h => by
    simp only [ETree.emit]
    rw [backR_append]
    refine ⟨ETree.backR_emit t base h, ⟨fun c hc => ?_, trivial⟩⟩
    simp only [ENode.refs, List.mem_singleton] at hc
    have := ETree.root_emit t base
    rw [ETree.length_emit]; omega
  | .juxt a b, base, h => by
    simp only [ETree.emit]
    rw [backR_append, backR_append]
    refine ⟨⟨ETree.backR_emit a base h.juxt_left, ETree.backR_emit b _ h.juxt_right⟩, ⟨fun c hc => ?_, trivial⟩⟩
    have h1 := ETree.root_emit a base
    have h2 := ETree.root_emit b (base + (a.emit base).1.length)
    simp only [ENode.refs, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [List.length_append]
    simp only [ETree.length_emit] at h2 hc ⊢
    rcases hc with rfl | rfl <;> omega
  | .close t j p, base, h => by
    simp only [ETree.emit]
    rw [backR_append]
    refine ⟨ETree.backR_emit t base h, ⟨fun c hc => ?_, trivial⟩⟩
    simp only [ENode.refs, List.mem_singleton] at hc
    have := ETree.root_emit t base
    rw [ETree.length_emit]; omega
  | .scalar c t, base, h => by
    simp only [ETree.emit]
    rw [backR_append]
    refine ⟨ETree.backR_emit t base h, ⟨fun c' hc => ?_, trivial⟩⟩
    simp only [ENode.refs, List.mem_singleton] at hc
    have := ETree.root_emit t base
    rw [ETree.length_emit]; omega

/-- A node of one reference referring to the root of the tree before it. -/
theorem ETree.refs_one (t : ETree) (base : ℕ) (h : ((t.emit base).1.flatMap ENode.refs).Nodup ∧
      ∀ c ∈ (t.emit base).1.flatMap ENode.refs, base ≤ c ∧ c < (t.emit base).2) :
    ((t.emit base).1.flatMap ENode.refs ++ [(t.emit base).2]).Nodup ∧
      ∀ c ∈ (t.emit base).1.flatMap ENode.refs ++ [(t.emit base).2], base ≤ c ∧
        c < base + (t.emit base).1.length := by
  obtain ⟨n1, b1⟩ := h
  have hr := ETree.root_emit t base
  rw [ETree.length_emit]
  refine ⟨List.nodup_append.mpr ⟨n1, List.nodup_singleton _, fun a ha b hb hab => ?_⟩, fun c hc => ?_⟩
  · simp only [List.mem_singleton] at hb; rw [hb] at hab; rw [hab] at ha; have := (b1 _ ha).2; omega
  · rcases List.mem_append.mp hc with hc | hc
    · have := b1 c hc; omega
    · simp only [List.mem_singleton] at hc; subst hc
      have := ETree.one_le_size t; omega

/-- **The nodes written from a tree with plain leaves refer to each node at most once**, to nodes of the tree before
its root. -/
theorem ETree.refs_emit : ∀ (t : ETree) (base : ℕ), t.LeavesPlain →
    ((t.emit base).1.flatMap ENode.refs).Nodup ∧
      ∀ c ∈ (t.emit base).1.flatMap ENode.refs, base ≤ c ∧ c < (t.emit base).2
  | .node e, _, h => by
    simp only [ETree.emit, List.flatMap_cons, List.flatMap_nil, List.append_nil, h e (by simp [ETree.leafNodes])]
    simp
  | .rot t k, base, h => by
    have := ETree.refs_one t base (ETree.refs_emit t base h)
    simpa only [ETree.emit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ENode.refs] using this
  | .close t j p, base, h => by
    have := ETree.refs_one t base (ETree.refs_emit t base h)
    simpa only [ETree.emit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ENode.refs] using this
  | .scalar c t, base, h => by
    have := ETree.refs_one t base (ETree.refs_emit t base h)
    simpa only [ETree.emit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ENode.refs] using this
  | .juxt a b, base, h => by
    obtain ⟨n1, b1⟩ := ETree.refs_emit a base h.juxt_left
    obtain ⟨n2, b2⟩ := ETree.refs_emit b (base + (a.emit base).1.length) h.juxt_right
    have h1 := ETree.root_emit a base
    have h2 := ETree.root_emit b (base + (a.emit base).1.length)
    have s1 := ETree.one_le_size a
    have s2 := ETree.one_le_size b
    rw [ETree.length_emit] at h2 n2 b2
    simp only [ETree.emit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, ENode.refs,
      ETree.length_emit]
    refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨n1, n2, fun u hu v hv huv => ?_⟩, ?_, ?_⟩, ?_⟩
    · subst huv; have := (b1 u hu).2; have := (b2 u hv).1; omega
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
        List.nodup_nil, and_true]
      omega
    · intro u hu v hv huv
      subst huv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases List.mem_append.mp hu with hu | hu
      · have := b1 u hu; rcases hv with rfl | rfl <;> omega
      · have := b2 u hu; rcases hv with rfl | rfl <;> omega
    · intro c hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (hc | hc) | hc | hc
      · have := b1 c hc; omega
      · have := b2 c hc; omega
      · subst hc; omega
      · subst hc; omega

/-! ## The values of the nodes written from a tree -/

/-- **The value of an expression tree**, the steps of its nodes on the values of its subtrees. -/
def ETree.evalT {α : Type} (step : ENode → (ℕ → α) → α) (d : α) : ETree → α
  | .node e => step e fun _ => d
  | .rot t k => step (.rotate 0 k) fun _ => t.evalT step d
  | .juxt a b => step (.juxt 0 1) fun j => if j = 0 then a.evalT step d else b.evalT step d
  | .close t i p => step (.close 0 i p) fun _ => t.evalT step d
  | .scalar c t => step (.scalar c 0) fun _ => t.evalT step d

/-- **The subtrees of an expression tree**, in the order of their roots. -/
def ETree.subs : ETree → List ETree
  | .node e => [.node e]
  | .rot t k => t.subs ++ [.rot t k]
  | .juxt a b => a.subs ++ b.subs ++ [.juxt a b]
  | .close t i p => t.subs ++ [.close t i p]
  | .scalar c t => t.subs ++ [.scalar c t]

theorem ETree.length_subs : ∀ t : ETree, t.subs.length = t.size
  | .node _ => rfl
  | .rot t _ => by simp [ETree.subs, ETree.size, ETree.length_subs t]
  | .juxt a b => by simp [ETree.subs, ETree.size, ETree.length_subs a, ETree.length_subs b]; omega
  | .close t _ _ => by simp [ETree.subs, ETree.size, ETree.length_subs t]
  | .scalar _ t => by simp [ETree.subs, ETree.size, ETree.length_subs t]

theorem ETree.subs_last : ∀ t : ETree, t.subs[t.size - 1]? = some t
  | .node _ => rfl
  | .rot t _ => by
    rw [ETree.subs, List.getElem?_append_right (by rw [ETree.length_subs]; simp [ETree.size])]
    simp [ETree.length_subs, ETree.size]
  | .juxt a b => by
    rw [ETree.subs, List.getElem?_append_right (by simp [ETree.length_subs, ETree.size])]
    simp [ETree.length_subs, ETree.size]
  | .close t _ _ => by
    rw [ETree.subs, List.getElem?_append_right (by rw [ETree.length_subs]; simp [ETree.size])]
    simp [ETree.length_subs, ETree.size]
  | .scalar _ t => by
    rw [ETree.subs, List.getElem?_append_right (by rw [ETree.length_subs]; simp [ETree.size])]
    simp [ETree.length_subs, ETree.size]

/-- **A step that reads the values of the nodes a node refers to**, at their addresses. -/
structure StepLocal {α : Type} (step : ENode → (ℕ → α) → α) (d : α) : Prop where
  leaf : ∀ e env, e.refs = [] → step e env = step e fun _ => d
  rot : ∀ a k env, step (.rotate a k) env = step (.rotate 0 k) fun _ => env a
  juxt : ∀ a b env, step (.juxt a b) env = step (.juxt 0 1) fun j => if j = 0 then env a else env b
  close : ∀ a i p env, step (.close a i p) env = step (.close 0 i p) fun _ => env a
  scalar : ∀ c a env, step (.scalar c a) env = step (.scalar c 0) fun _ => env a

theorem stepLocal_legs (K : RecordKit) (ws : WordProgram) :
    StepLocal (fun e env => e.legs K ws env) none where
  leaf e env h := by cases e <;> simp_all [ENode.refs, ENode.legs]
  rot _ _ _ := rfl
  juxt _ _ _ := rfl
  close _ _ _ _ := rfl
  scalar _ _ _ := rfl

theorem stepLocal_value (K : RecordKit) (ws : WordProgram) :
    StepLocal (fun e env => e.value K ws env) NVal.unit where
  leaf e env h := by cases e <;> simp_all [ENode.refs, ENode.value]
  rot _ _ _ := rfl
  juxt _ _ _ := rfl
  close _ _ _ _ := rfl
  scalar _ _ _ := rfl

theorem emit_get_left {α : Type} (l : List α) (N : α) {j : ℕ} (h : j < l.length) : (l ++ [N])[j]? = l[j]? :=
  List.getElem?_append_left h

theorem emit_get_last {α : Type} (l : List α) (N : α) : (l ++ [N])[l.length]? = some N := by
  simp

theorem get_app_left {α : Type} (l₁ l₂ : List α) {j : ℕ} (h : j < l₁.length) : (l₁ ++ l₂)[j]? = l₁[j]? :=
  List.getElem?_append_left h

theorem get_app_right {α : Type} (l₁ l₂ : List α) (j : ℕ) : (l₁ ++ l₂)[l₁.length + j]? = l₂[j]? := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The block of a subtree of a tree of one child. -/
theorem block_unary (es : List ENode) (t : ETree) (base : ℕ) (N : ENode)
    (hb : ∀ j, j < t.size + 1 → es[base + j]? = ((t.emit base).1 ++ [N])[j]?) :
    (∀ j, j < t.size → es[base + j]? = (t.emit base).1[j]?) ∧ es[base + t.size]? = some N := by
  refine ⟨fun j h => ?_, ?_⟩
  · rw [hb j (by omega), emit_get_left _ _ (by rw [ETree.length_emit]; exact h)]
  · rw [hb t.size (by omega)]
    have := emit_get_last (t.emit base).1 N
    rwa [ETree.length_emit] at this

/-- The root value read off a tree written inside a list of nodes. -/
theorem ETree.scan_root {α : Type} (step : ENode → (ℕ → α) → α) (d : α) (es : List ENode) (t : ETree) (base i : ℕ)
    (hi : (t.emit base).2 < i) (hil : i ≤ es.length)
    (ih : ∀ j (h : j < t.size), (scanFrom step d [] es).getD (base + j) d =
      (t.subs[j]'(by rw [ETree.length_subs]; exact h)).evalT step d) :
    (scanFrom step d [] (es.take i)).getD (t.emit base).2 d = t.evalT step d := by
  have hr := ETree.root_emit t base
  have sp := ETree.one_le_size t
  rw [scanFrom_take_getD _ _ es _ _ hi hil]
  have := ih (t.size - 1) (by omega)
  rw [show base + (t.size - 1) = (t.emit base).2 by omega] at this
  rw [this]
  have hl' := ETree.subs_last t
  rw [List.getElem?_eq_getElem (by rw [ETree.length_subs]; omega)] at hl'
  exact congrArg _ (Option.some.inj hl')

/-- A node of a list read at its address. -/
theorem get_of_some {es : List ENode} {i : ℕ} {N : ENode} (h : es[i]? = some N) : ∃ hi : i < es.length, es[i] = N :=
  List.getElem?_eq_some_iff.mp h

/-- **The values of the nodes written from a tree** inside a list of nodes are the values of its subtrees. -/
theorem ETree.scan_emit {α : Type} (step : ENode → (ℕ → α) → α) (d : α) (hl : StepLocal step d)
    (es : List ENode) : ∀ (t : ETree) (base : ℕ), t.LeavesPlain →
    (∀ j, j < t.size → es[base + j]? = (t.emit base).1[j]?) →
    ∀ j (h : j < t.size), (scanFrom step d [] es).getD (base + j) d =
      (t.subs[j]'(by rw [ETree.length_subs]; exact h)).evalT step d := by
  intro t
  induction t with
  | node e =>
    intro base hp hb j hj
    have hj0 : j = 0 := by simp [ETree.size] at hj; omega
    subst hj0
    have he : es[base + 0]? = some e := by rw [hb 0 hj]; rfl
    obtain ⟨hlen, he'⟩ := get_of_some he
    rw [scanFrom_nil_getD _ _ es _ hlen, he', hl.leaf e _ (hp e (by simp [ETree.leafNodes]))]
    rfl
  | rot t k ih =>
    intro base hp hb j hj
    obtain ⟨hbt, he⟩ := block_unary es t base (.rotate (t.emit base).2 k) (fun j h => by
      rw [hb j (by simpa [ETree.size] using h)]; rfl)
    have ih' := ih base hp hbt
    by_cases hjt : j < t.size
    · rw [ih' j hjt]
      simp [ETree.subs, List.getElem_append_left (by rw [ETree.length_subs]; exact hjt)]
    · have hjs : j = t.size := by simp [ETree.size] at hj; omega
      subst hjs
      obtain ⟨hlen, he'⟩ := get_of_some he
      rw [scanFrom_nil_getD _ _ es _ hlen, he', hl.rot]
      have hr := ETree.root_emit t base
      have hsub : (ETree.rot t k).subs[t.size]'(by rw [ETree.length_subs]; exact hj) = .rot t k := by
        simp [ETree.subs, ← ETree.length_subs t]
      rw [hsub]
      simp only [ETree.evalT]
      congr 1
      funext _
      exact ETree.scan_root step d es t base _ (by omega) (by omega) ih'
  | close t i p ih =>
    intro base hp hb j hj
    obtain ⟨hbt, he⟩ := block_unary es t base (.close (t.emit base).2 i p) (fun j h => by
      rw [hb j (by simpa [ETree.size] using h)]; rfl)
    have ih' := ih base hp hbt
    by_cases hjt : j < t.size
    · rw [ih' j hjt]
      simp [ETree.subs, List.getElem_append_left (by rw [ETree.length_subs]; exact hjt)]
    · have hjs : j = t.size := by simp [ETree.size] at hj; omega
      subst hjs
      obtain ⟨hlen, he'⟩ := get_of_some he
      rw [scanFrom_nil_getD _ _ es _ hlen, he', hl.close]
      have hr := ETree.root_emit t base
      have hsub : (ETree.close t i p).subs[t.size]'(by rw [ETree.length_subs]; exact hj) = .close t i p := by
        simp [ETree.subs, ← ETree.length_subs t]
      rw [hsub]
      simp only [ETree.evalT]
      congr 1
      funext _
      exact ETree.scan_root step d es t base _ (by omega) (by omega) ih'
  | scalar c t ih =>
    intro base hp hb j hj
    obtain ⟨hbt, he⟩ := block_unary es t base (.scalar c (t.emit base).2) (fun j h => by
      rw [hb j (by simpa [ETree.size] using h)]; rfl)
    have ih' := ih base hp hbt
    by_cases hjt : j < t.size
    · rw [ih' j hjt]
      simp [ETree.subs, List.getElem_append_left (by rw [ETree.length_subs]; exact hjt)]
    · have hjs : j = t.size := by simp [ETree.size] at hj; omega
      subst hjs
      obtain ⟨hlen, he'⟩ := get_of_some he
      rw [scanFrom_nil_getD _ _ es _ hlen, he', hl.scalar]
      have hr := ETree.root_emit t base
      have hsub : (ETree.scalar c t).subs[t.size]'(by rw [ETree.length_subs]; exact hj) = .scalar c t := by
        simp [ETree.subs, ← ETree.length_subs t]
      rw [hsub]
      simp only [ETree.evalT]
      congr 1
      funext _
      exact ETree.scan_root step d es t base _ (by omega) (by omega) ih'
  | juxt a b iha ihb =>
    intro base hp hb j hj
    have hla := ETree.length_emit a base
    have hemit : (ETree.juxt a b).emit base = ((a.emit base).1 ++ ((b.emit (base + a.size)).1 ++
        [.juxt (a.emit base).2 (b.emit (base + a.size)).2]), base + a.size + b.size) := by
      simp [ETree.emit, ETree.length_emit]
    have hba : ∀ j, j < a.size → es[base + j]? = (a.emit base).1[j]? := fun j h => by
      rw [hb j (by simp [ETree.size]; omega), hemit]
      exact get_app_left _ _ (by rw [hla]; exact h)
    have hcb : ∀ j, j < b.size + 1 → es[base + a.size + j]? =
        ((b.emit (base + a.size)).1 ++ [.juxt (a.emit base).2 (b.emit (base + a.size)).2])[j]? := fun j h => by
      rw [show base + a.size + j = base + (a.size + j) by omega, hb (a.size + j) (by simp [ETree.size]; omega),
        hemit]
      have := get_app_right (a.emit base).1 ((b.emit (base + a.size)).1 ++
        [.juxt (a.emit base).2 (b.emit (base + a.size)).2]) j
      rwa [hla] at this
    obtain ⟨hbb, he⟩ := block_unary es b (base + a.size) _ hcb
    have iha' := iha base hp.juxt_left hba
    have ihb' := ihb (base + a.size) hp.juxt_right hbb
    have hra := ETree.root_emit a base
    have hrb := ETree.root_emit b (base + a.size)
    have sa := ETree.one_le_size a
    have sb := ETree.one_le_size b
    by_cases hja : j < a.size
    · rw [iha' j hja]
      simp [ETree.subs, List.getElem_append_left (by rw [ETree.length_subs]; exact hja)]
    · by_cases hjb : j < a.size + b.size
      · have := ihb' (j - a.size) (by omega)
        rw [show base + a.size + (j - a.size) = base + j by omega] at this
        rw [this]
        simp only [ETree.subs]
        rw [List.getElem_append_left (by simp [ETree.length_subs]; omega),
          List.getElem_append_right (by rw [ETree.length_subs]; omega)]
        simp [ETree.length_subs]
      · have hjs : j = a.size + b.size := by simp [ETree.size] at hj; omega
        subst hjs
        rw [← Nat.add_assoc] at ⊢
        obtain ⟨hlen, he'⟩ := get_of_some he
        rw [scanFrom_nil_getD _ _ es _ hlen, he', hl.juxt]
        have hsub : (ETree.juxt a b).subs[a.size + b.size]'(by rw [ETree.length_subs]; exact hj) = .juxt a b := by
          simp [ETree.subs, ← ETree.length_subs a, ← ETree.length_subs b]
        rw [hsub]
        simp only [ETree.evalT]
        congr 1
        funext c
        split_ifs with hc
        · exact ETree.scan_root step d es a base _ (by omega) (by omega) iha'
        · exact ETree.scan_root step d es b (base + a.size) _ (by omega) (by omega) ihb'

/-! ## The items of an expression tree -/

/-- The items of an expression tree. -/
def ETree.legsT (K : RecordKit) (ws : WordProgram) (t : ETree) : Option (List Item × List Item) :=
  t.evalT (fun e env => e.legs K ws env) none

/-- The value of an expression tree. -/
def ETree.valT (K : RecordKit) (ws : WordProgram) (t : ETree) : NVal :=
  t.evalT (fun e env => e.value K ws env) NVal.unit

/-- **The cuts of an expression tree**: its leaves are fixed tensors on no source and cups, on nodes of the program;
every rotation cuts the items of its argument at an item boundary; every closing cuts them around the string of its
node followed by its dual. -/
def ETree.Cuts (K : RecordKit) (ws : WordProgram) : ETree → Prop
  | .node (.fixed _ s g) => s = [] ∧ ∀ p ∈ g, p < ws.length
  | .node (.cup p) => p < ws.length
  | .node _ => False
  | .rot t k => t.Cuts K ws ∧ ∀ x, t.legsT K ws = some x → (splitItems ws k x.2).isSome
  | .juxt a b => a.Cuts K ws ∧ b.Cuts K ws
  | .close t i p => t.Cuts K ws ∧ p < ws.length ∧ ∀ x, t.legsT K ws = some x → CloseCuts ws i p x.2
  | .scalar _ t => t.Cuts K ws

/-- **A tree with its cuts has its items at the root.** -/
theorem ETree.legsOK_root (K : RecordKit) (ws : WordProgram) :
    ∀ t : ETree, t.Cuts K ws → LegsOK ws (t.legsT K ws) (t.valT K ws)
  | .node (.fixed t s g), h => by
    obtain ⟨hs, hg⟩ := h; subst hs; exact legsOK_fixed K ws (fun _ => none) (fun _ => NVal.unit) t g hg
  | .node (.cup p), h => legsOK_cup K ws (fun _ => none) (fun _ => NVal.unit) p h
  | .rot t k, h => legsOK_rotate K ws (fun _ => t.legsT K ws) (fun _ => t.valT K ws) 0 k
      (ETree.legsOK_root K ws t h.1) h.2
  | .juxt a b, h => legsOK_juxt K ws (fun j => if j = 0 then a.legsT K ws else b.legsT K ws)
      (fun j => if j = 0 then a.valT K ws else b.valT K ws) 0 1 (ETree.legsOK_root K ws a h.1)
      (ETree.legsOK_root K ws b h.2)
  | .close t i p, h => legsOK_close K ws (fun _ => t.legsT K ws) (fun _ => t.valT K ws) 0 i p
      (ETree.legsOK_root K ws t h.1) h.2.2
  | .scalar c t, h => legsOK_scalar K ws (fun _ => t.legsT K ws) (fun _ => t.valT K ws) c 0
      (ETree.legsOK_root K ws t h)
  | .node (.juxt _ _), h => h.elim
  | .node (.placeCup _ _ _), h => h.elim
  | .node (.rotate _ _), h => h.elim
  | .node (.close _ _ _), h => h.elim
  | .node (.apply _ _), h => h.elim
  | .node (.scalar _ _), h => h.elim
  | .node (.fixedMap _ _ _), h => h.elim
  | .node (.transport _ _ _), h => h.elim
  | .node (.detached _ _), h => h.elim
  | .node (.mtensor _ _), h => h.elim
  | .node (.mcomp _ _), h => h.elim
  | .node (.bend _ _), h => h.elim
  | .node (.ident _), h => h.elim
  | .node (.rotMap _ _ _ _), h => h.elim

/-- **Every subtree of a tree with its cuts has its items.** -/
theorem ETree.legsOK_subs (K : RecordKit) (ws : WordProgram) :
    ∀ t : ETree, t.Cuts K ws → ∀ u ∈ t.subs, LegsOK ws (u.legsT K ws) (u.valT K ws)
  | .node e, h, u, hu => by
    simp only [ETree.subs, List.mem_singleton] at hu; subst hu; exact ETree.legsOK_root K ws _ h
  | .rot t k, h, u, hu => by
    simp only [ETree.subs, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact ETree.legsOK_subs K ws t h.1 u hu
    · exact ETree.legsOK_root K ws _ h
  | .juxt a b, h, u, hu => by
    simp only [ETree.subs, List.mem_append, List.mem_singleton] at hu
    rcases hu with (hu | hu) | rfl
    · exact ETree.legsOK_subs K ws a h.1 u hu
    · exact ETree.legsOK_subs K ws b h.2 u hu
    · exact ETree.legsOK_root K ws _ h
  | .close t i p, h, u, hu => by
    simp only [ETree.subs, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact ETree.legsOK_subs K ws t h.1 u hu
    · exact ETree.legsOK_root K ws _ h
  | .scalar c t, h, u, hu => by
    simp only [ETree.subs, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact ETree.legsOK_subs K ws t h u hu
    · exact ETree.legsOK_root K ws _ h

/-- The leaves of a tree with its cuts refer to nothing. -/
theorem ETree.Cuts.leavesPlain {K : RecordKit} {ws : WordProgram} :
    ∀ {t : ETree}, t.Cuts K ws → t.LeavesPlain
  | .node (.fixed _ _ _), _ => fun e he => by simp [ETree.leafNodes] at he; subst he; rfl
  | .node (.cup _), _ => fun e he => by simp [ETree.leafNodes] at he; subst he; rfl
  | .rot t _, h => ETree.Cuts.leavesPlain (t := t) h.1
  | .juxt a b, h => fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact ETree.Cuts.leavesPlain (t := a) h.1 e he
      · exact ETree.Cuts.leavesPlain (t := b) h.2 e he
  | .close t _ _, h => ETree.Cuts.leavesPlain (t := t) h.1
  | .scalar _ t, h => ETree.Cuts.leavesPlain (t := t) h
  | .node (.juxt _ _), h => h.elim
  | .node (.placeCup _ _ _), h => h.elim
  | .node (.rotate _ _), h => h.elim
  | .node (.close _ _ _), h => h.elim
  | .node (.apply _ _), h => h.elim
  | .node (.scalar _ _), h => h.elim
  | .node (.fixedMap _ _ _), h => h.elim
  | .node (.transport _ _ _), h => h.elim
  | .node (.detached _ _), h => h.elim
  | .node (.mtensor _ _), h => h.elim
  | .node (.mcomp _ _), h => h.elim
  | .node (.bend _ _), h => h.elim
  | .node (.ident _), h => h.elim
  | .node (.rotMap _ _ _ _), h => h.elim

/-- **The nodes written from a tree with its cuts refer to nodes of the program**, and are fixed tensors on no
source, cups, rotations, juxtapositions, closings or fixed scalars. -/
theorem ETree.Cuts.emit {K : RecordKit} {ws : WordProgram} :
    ∀ {t : ETree}, t.Cuts K ws → ∀ (base : ℕ), ∀ e ∈ (t.emit base).1, e.NodesBelow ws.length ∧
      ((∃ c g, e = .fixed c [] g) ∨ (∃ p, e = .cup p) ∨ (∃ a k, e = .rotate a k) ∨ (∃ a b, e = .juxt a b) ∨
        (∃ a i p, e = .close a i p) ∨ ∃ c a, e = .scalar c a)
  | .node (.fixed c s g), h, base, e, he => by
    simp only [ETree.emit, List.mem_singleton] at he; subst he
    obtain ⟨hs, hg⟩ := h; subst hs
    exact ⟨⟨fun p hp => by simp at hp, hg⟩, Or.inl ⟨c, g, rfl⟩⟩
  | .node (.cup p), h, base, e, he => by
    simp only [ETree.emit, List.mem_singleton] at he; subst he
    exact ⟨h, Or.inr (Or.inl ⟨p, rfl⟩)⟩
  | .rot t k, h, base, e, he => by
    simp only [ETree.emit, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact ETree.Cuts.emit (t := t) h.1 base e he
    · exact ⟨trivial, Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))⟩
  | .juxt a b, h, base, e, he => by
    simp only [ETree.emit, List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | rfl
    · exact ETree.Cuts.emit (t := a) h.1 base e he
    · exact ETree.Cuts.emit (t := b) h.2 _ e he
    · exact ⟨trivial, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))⟩
  | .close t i p, h, base, e, he => by
    simp only [ETree.emit, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact ETree.Cuts.emit (t := t) h.1 base e he
    · exact ⟨h.2.1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl⟩))))⟩
  | .scalar c t, h, base, e, he => by
    simp only [ETree.emit, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact ETree.Cuts.emit (t := t) h base e he
    · exact ⟨trivial, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩))))⟩
  | .node (.juxt _ _), h, _, _, _ => h.elim
  | .node (.placeCup _ _ _), h, _, _, _ => h.elim
  | .node (.rotate _ _), h, _, _, _ => h.elim
  | .node (.close _ _ _), h, _, _, _ => h.elim
  | .node (.apply _ _), h, _, _, _ => h.elim
  | .node (.scalar _ _), h, _, _, _ => h.elim
  | .node (.fixedMap _ _ _), h, _, _, _ => h.elim
  | .node (.transport _ _ _), h, _, _, _ => h.elim
  | .node (.detached _ _), h, _, _, _ => h.elim
  | .node (.mtensor _ _), h, _, _, _ => h.elim
  | .node (.mcomp _ _), h, _, _, _ => h.elim
  | .node (.bend _ _), h, _, _, _ => h.elim
  | .node (.ident _), h, _, _, _ => h.elim
  | .node (.rotMap _ _ _ _), h, _, _, _ => h.elim

/-! ## A program of leaves and duals -/

/-- **A program of leaves and of duals of earlier nodes.** -/
def ProgramOfLeaves (ws : WordProgram) : Prop :=
  ∀ (i : ℕ) (h : i < ws.length), (∃ a b, ws[i] = .letter a b) ∨ ∃ q, q < i ∧ ws[i] = .dual q

/-- **A program of leaves and duals refers backwards.** -/
theorem backward_of_leaves (ws : WordProgram) (h : ProgramOfLeaves ws) : Backward ws := by
  intro i hi
  rcases h i hi with ⟨a, b, hab⟩ | ⟨q, hq, hd⟩
  · rw [hab]; trivial
  · rw [hd]; exact hq

theorem readsFrom_eq (ws : WordProgram) : ∀ acc : List Word,
    WordProgram.readsFrom acc ws = scanFrom (fun n env => WordNode.read env n) [] acc ws := by
  induction ws with
  | nil => intro acc; rfl
  | cons n rest ih => intro acc; exact ih _

theorem word_eq_read (ws : WordProgram) (i : ℕ) (hi : i < ws.length) :
    ws.word i = WordNode.read
      (fun j => (scanFrom (fun n env => WordNode.read env n) [] [] (ws.take i)).getD j []) ws[i] := by
  unfold WordProgram.word WordProgram.reads
  rw [readsFrom_eq]
  exact scanFrom_nil_getD _ _ ws i hi

/-- The string of a leaf. -/
theorem word_letter (ws : WordProgram) (i : ℕ) (hi : i < ws.length) (a : ℕ) (b : Bool)
    (h : ws[i] = .letter a b) : ws.word i = [(a, b)] := by
  rw [word_eq_read ws i hi, h]; rfl

/-- **The string of a dual node** is the dual of the string of the earlier node. -/
theorem word_dual (ws : WordProgram) (i : ℕ) (hi : i < ws.length) (q : ℕ) (hq : q < i) (h : ws[i] = .dual q) :
    ws.word i = WordNode.dualWord (ws.word q) := by
  rw [word_eq_read ws i hi, h]
  simp only [WordNode.read]
  congr 1
  unfold WordProgram.word WordProgram.reads
  rw [readsFrom_eq]
  exact scanFrom_take_getD _ _ ws i q hq (by omega)

/-- **Every node of a program of leaves and duals has a string of one letter.** -/
theorem length_word_of_leaves (ws : WordProgram) (h : ProgramOfLeaves ws) :
    ∀ i < ws.length, (ws.word i).length = 1 := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rcases h i hi with ⟨a, b, hab⟩ | ⟨q, hq, hd⟩
  · rw [word_letter ws i hi a b hab]; rfl
  · rw [word_dual ws i hi q hq hd]
    simp [WordNode.dualWord, ih q hq (by omega)]

theorem word_eq_nil (ws : WordProgram) (p : ℕ) (hp : ws.length ≤ p) : ws.word p = [] := by
  unfold WordProgram.word WordProgram.reads
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · rw [WordProgram.length_readsFrom]; simp; omega

theorem length_word_le_of_leaves (ws : WordProgram) (h : ProgramOfLeaves ws) (p : ℕ) :
    (ws.word p).length ≤ 1 := by
  by_cases hp : p < ws.length
  · rw [length_word_of_leaves ws h p hp]
  · rw [word_eq_nil ws p (by omega)]; simp

theorem length_legWord_le_of_leaves (ws : WordProgram) (h : ProgramOfLeaves ws) :
    ∀ l : List ℕ, (legWord ws l).length ≤ l.length
  | [] => by simp [legWord]
  | p :: l => by
    have := length_legWord_le_of_leaves ws h l
    have := length_word_le_of_leaves ws h p
    simp only [legWord, List.flatMap_cons, List.length_append, List.length_cons] at *
    omega

/-- **A cut of items of one letter each** after `n` of them. -/
theorem splitItems_ones (ws : WordProgram) : ∀ (n : ℕ) (l : List Item), (∀ it ∈ l, (it.word ws).length = 1) →
    n ≤ l.length → splitItems ws n l = some (l.take n, l.drop n)
  | 0, [], _, _ => by simp [splitItems]
  | n + 1, [], _, h => by simp at h
  | 0, it :: l, _, _ => by simp [splitItems]
  | n + 1, it :: l, h1, h2 => by
    unfold splitItems
    have hit := h1 it (by simp)
    rw [if_neg (by omega), if_pos (by omega), hit, show n + 1 - 1 = n by omega,
      splitItems_ones ws n l (fun i hi => h1 i (by simp [hi])) (by simpa using h2)]
    rfl

end SymPlGH.Paper.Section14Record
