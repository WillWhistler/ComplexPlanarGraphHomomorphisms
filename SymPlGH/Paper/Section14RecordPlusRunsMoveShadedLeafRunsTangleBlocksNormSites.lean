module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksFreshPorts

/-!
# The nodes written by the normal form occur at one place of its tree (Lemma 14.40, (R3); Lemma 14.22)

Let a program refer backwards, with flattened nodes (`PlusCatalogue.FlatCat`), and let `t` be a tree whose nodes lie
below `b`, put into normal form (`RTree.norm`) from a program `s` of at least `b` nodes. The normal form merges two
crossings into one by a concatenation (and a dual), and absorbs a crossing into a readout leaf by a dual and two
concatenations; each node it writes is taken into exactly one later node, once. So (`norm_sites`):

* a node `q` with `b ≤ q` written before `s` has no occurrence at the nodes of the normal tree (`TreeQFree`);
* a node `q` written by the normal form occurs at exactly one place of the normal tree (`TreeQSite`): once in the node
  of one crossing, read at its two sides, with no occurrence below that crossing; or once in the node of one readout
  leaf; and nowhere else.

A node has no occurrence at the nodes of a tree whose nodes are earlier (`treeQFree_of_below`); in particular a node
written by the normal form has none in the node of a readout leaf before it. The items of a tree with no occurrence
of `q` carry none in their ports, nor in the ports of their duals (`ports_free_of_treeQFree`,
`dualPorts_free_of_treeQFree`); the items of a tree with one place of `q` carry `q` in their ports, and in the ports
of their duals, at one place (`PortSite`): the two sides of one crossing, once each, or one readout node, once
(`portSite_of_treeQSite`, `dualPortSite_of_treeQSite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

variable (Cat ws) in
/-- The occurrences of the node `q` in the port of the node `m`. -/
def nodeOccs (q m : ℕ) : List (ℕ × Bool) :=
  portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws m, false)

theorem length_portOccs_true (q m : ℕ) :
    (portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws m, true)).length =
      (nodeOccs Cat ws q m).length := by
  rw [portOccs_true_eq, List.length_map]; rfl

/-! ## Where a node occurs in a tree -/

section Sites

variable (Cat ws)

mutual
/-- **No node of the tree carries an occurrence of `q`.** -/
def TreeQFree (q : ℕ) : RTree → Prop
  | .equality cs => ForestQFree q cs
  | .crossing _ p _ c => (nodeOccs Cat ws q p).length = 0 ∧ TreeQFree q c
  | .readout _ _ z _ => (nodeOccs Cat ws q z).length = 0
  | .corner _ => True

/-- No node of the forest carries an occurrence of `q`. -/
def ForestQFree (q : ℕ) : RForest → Prop
  | .nil => True
  | .cons t rest => TreeQFree q t ∧ ForestQFree q rest
end

mutual
/-- **The node `q` occurs at exactly one place of the tree**: once in the node of one crossing, nothing below it
carrying `q`, or once in the node of one readout leaf; no other node carries `q`. -/
def TreeQSite (q : ℕ) : RTree → Prop
  | .equality cs => ForestQSite q cs
  | .crossing _ p _ c => ((nodeOccs Cat ws q p).length = 1 ∧ TreeQFree Cat ws q c) ∨
      ((nodeOccs Cat ws q p).length = 0 ∧ TreeQSite q c)
  | .readout _ _ z _ => (nodeOccs Cat ws q z).length = 1
  | .corner _ => False

/-- The node `q` occurs at exactly one place of the forest. -/
def ForestQSite (q : ℕ) : RForest → Prop
  | .nil => False
  | .cons t rest => (TreeQSite q t ∧ ForestQFree Cat ws q rest) ∨ (TreeQFree Cat ws q t ∧ ForestQSite q rest)
end

/-- No tree of the list carries an occurrence of `q`. -/
def ListQFree (q : ℕ) (L : List RTree) : Prop := ∀ u ∈ L, TreeQFree Cat ws q u

/-- The node `q` occurs at exactly one place of the trees of the list. -/
def ListQSite (q : ℕ) : List RTree → Prop
  | [] => False
  | u :: L => (TreeQSite Cat ws q u ∧ ListQFree Cat ws q L) ∨ (TreeQFree Cat ws q u ∧ ListQSite q L)

end Sites

variable {q : ℕ}

theorem listQFree_append {A B : List RTree} (hA : ListQFree Cat ws q A) (hB : ListQFree Cat ws q B) :
    ListQFree Cat ws q (A ++ B) := fun u hu => by
  rcases List.mem_append.mp hu with h | h
  · exact hA u h
  · exact hB u h

theorem listQSite_append : ∀ {A B : List RTree},
    (ListQSite Cat ws q A ∧ ListQFree Cat ws q B) ∨ (ListQFree Cat ws q A ∧ ListQSite Cat ws q B) →
    ListQSite Cat ws q (A ++ B)
  | [], _, h => by
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · exact h.elim
    · exact h
  | u :: A, B, h => by
    simp only [List.cons_append, ListQSite]
    rcases h with ⟨h | h, hB⟩ | ⟨hA, hs⟩
    · exact .inl ⟨h.1, listQFree_append h.2 hB⟩
    · exact .inr ⟨h.1, listQSite_append (.inl ⟨h.2, hB⟩)⟩
    · exact .inr ⟨hA u List.mem_cons_self,
        listQSite_append (.inr ⟨fun v hv => hA v (List.mem_cons_of_mem _ hv), hs⟩)⟩

theorem forestQFree_iff : ∀ cs : RForest, ForestQFree Cat ws q cs ↔ ListQFree Cat ws q cs.trees
  | .nil => by simp [ForestQFree, ListQFree, RForest.trees]
  | .cons t rest => by
    simp only [ForestQFree, RForest.trees, forestQFree_iff rest, ListQFree, List.mem_cons, forall_eq_or_imp]

theorem forestQSite_iff : ∀ cs : RForest, ForestQSite Cat ws q cs ↔ ListQSite Cat ws q cs.trees
  | .nil => by simp [ForestQSite, ListQSite, RForest.trees]
  | .cons t rest => by
    simp only [ForestQSite, RForest.trees, ListQSite, forestQSite_iff rest, forestQFree_iff rest]

theorem ofTrees_trees : ∀ L : List RTree, (RForest.ofTrees L).trees = L
  | [] => rfl
  | t :: L => by simp only [RForest.ofTrees, RForest.trees, ofTrees_trees L]

theorem treeQFree_collapse {L : List RTree} (h : ListQFree Cat ws q L) : TreeQFree Cat ws q (RTree.collapse L) := by
  match L, h with
  | [], _ => exact trivial
  | [t], h => exact h t List.mem_cons_self
  | t :: u :: ts, h =>
    show ForestQFree Cat ws q (RForest.ofTrees (t :: u :: ts))
    rw [forestQFree_iff, ofTrees_trees]; exact h

theorem treeQSite_collapse {L : List RTree} (h : ListQSite Cat ws q L) : TreeQSite Cat ws q (RTree.collapse L) := by
  match L, h with
  | [], h => exact h.elim
  | [t], h =>
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact h.elim
  | t :: u :: ts, h =>
    show ForestQSite Cat ws q (RForest.ofTrees (t :: u :: ts))
    rw [forestQSite_iff, ofTrees_trees]; exact h

theorem listQFree_spliceOne {u : RTree} (h : TreeQFree Cat ws q u) : ListQFree Cat ws q u.spliceOne := by
  cases u with
  | equality cs => exact (forestQFree_iff cs).mp h
  | _ => intro v hv; simp only [RTree.spliceOne, List.mem_singleton] at hv; subst hv; exact h

theorem listQSite_spliceOne {u : RTree} (h : TreeQSite Cat ws q u) : ListQSite Cat ws q u.spliceOne := by
  cases u with
  | equality cs => exact (forestQSite_iff cs).mp h
  | _ => exact .inl ⟨h, fun v hv => by simp at hv⟩

/-! ## Occurrences in the nodes written by the normal form -/

section Flat

variable (hF : Cat.FlatCat) (hB : Backward ws) (hq : q < ws.length)
include hF hB hq

theorem length_nodeOccs_lt {m : ℕ} (h : m < q) : (nodeOccs Cat ws q m).length = 0 := by
  unfold nodeOccs; rw [portOccs_flat_of_lt hF hB hq h]; rfl

theorem length_nodeOccs_cat {m a c : ℕ} (hm : m < ws.length) (h : ws.getD m .empty = .cat a c) :
    (nodeOccs Cat ws q m).length = (if m = q then 1 else 0) + (nodeOccs Cat ws q a).length +
      (nodeOccs Cat ws q c).length := by
  unfold nodeOccs; rw [(hF ws hB m hm q hq).1 a c h]
  simp only [List.length_append, List.length_map]
  split <;> simp

theorem length_nodeOccs_dual {m j : ℕ} (hm : m < ws.length) (h : ws.getD m .empty = .dual j) :
    (nodeOccs Cat ws q m).length = (if m = q then 1 else 0) + (nodeOccs Cat ws q j).length := by
  have e := length_portOccs_true (Cat := Cat) (ws := ws) q j
  unfold nodeOccs at e ⊢; rw [(hF ws hB m hm q hq).2.1 j h]
  simp only [List.length_append, e]
  split <;> simp

/-- **The node of two merged crossings carries the occurrences of their nodes, and once the nodes written for it.** -/
theorem length_nodeOccs_merge {base more : WordProgram} {p p₂ : ℕ} {inv inv₂ : Bool}
    (hws : ws = (mergeNodes base p inv p₂ inv₂).2.2 ++ more) (hp : p < base.length) (hp₂ : p₂ < base.length) :
    (nodeOccs Cat ws q (mergeNodes base p inv p₂ inv₂).1).length =
      (if base.length ≤ q ∧ q < (mergeNodes base p inv p₂ inv₂).2.2.length then 1 else 0) +
        (nodeOccs Cat ws q p).length + (nodeOccs Cat ws q p₂).length := by
  unfold mergeNodes at hws ⊢
  by_cases he : inv = inv₂
  · subst he
    rw [if_pos rfl] at hws ⊢
    obtain ⟨hg, hlt⟩ := getD_appended (base := base) (new := [mergeNode p p₂ inv]) (more := more)
      (by simpa using hws) (i := 0) (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero, mergeNode] at hg hlt
    simp only [List.length_append, List.length_singleton]
    cases inv
    · simp only [Bool.false_eq_true, ↓reduceIte] at hg
      rw [length_nodeOccs_cat hF hB hq hlt hg]
      by_cases h1 : base.length = q
      · subst h1
        rw [length_nodeOccs_lt hF hB hq hp, length_nodeOccs_lt hF hB hq hp₂]; simp
      · rw [if_neg h1, if_neg (by omega)]; try omega
    · simp only [↓reduceIte] at hg
      rw [length_nodeOccs_cat hF hB hq hlt hg]
      by_cases h1 : base.length = q
      · subst h1
        rw [length_nodeOccs_lt hF hB hq hp, length_nodeOccs_lt hF hB hq hp₂]; simp
      · rw [if_neg h1, if_neg (by omega)]; try omega
  · rw [if_neg he] at hws ⊢
    cases inv <;> cases inv₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, not_true_eq_false] at he hws ⊢
    · obtain ⟨hg0, hlt0⟩ := getD_appended (base := base) (new := [.dual p₂, .cat base.length p]) (more := more)
        (by simpa using hws) (i := 0) (by simp)
      obtain ⟨hg1, hlt1⟩ := getD_appended (base := base) (new := [.dual p₂, .cat base.length p]) (more := more)
        (by simpa using hws) (i := 1) (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hg0 hg1 hlt0
      rw [length_nodeOccs_cat hF hB hq hlt1 hg1, length_nodeOccs_dual hF hB hq hlt0 hg0]
      simp only [List.length_append, List.length_cons, List.length_nil]
      by_cases h1 : base.length = q
      · subst h1
        rw [length_nodeOccs_lt hF hB hq hp, length_nodeOccs_lt hF hB hq hp₂]; simp
      · by_cases h2 : base.length + 1 = q
        · subst h2
          rw [length_nodeOccs_lt hF hB hq (by omega : p < base.length + 1),
            length_nodeOccs_lt hF hB hq (by omega : p₂ < base.length + 1)]; simp
        · rw [if_neg h1, if_neg h2, if_neg (by omega)]; try omega
    · obtain ⟨hg0, hlt0⟩ := getD_appended (base := base) (new := [.dual p, .cat p₂ base.length]) (more := more)
        (by simpa using hws) (i := 0) (by simp)
      obtain ⟨hg1, hlt1⟩ := getD_appended (base := base) (new := [.dual p, .cat p₂ base.length]) (more := more)
        (by simpa using hws) (i := 1) (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hg0 hg1 hlt0
      rw [length_nodeOccs_cat hF hB hq hlt1 hg1, length_nodeOccs_dual hF hB hq hlt0 hg0]
      simp only [List.length_append, List.length_cons, List.length_nil]
      by_cases h1 : base.length = q
      · subst h1
        rw [length_nodeOccs_lt hF hB hq hp, length_nodeOccs_lt hF hB hq hp₂]; simp
      · by_cases h2 : base.length + 1 = q
        · subst h2
          rw [length_nodeOccs_lt hF hB hq (by omega : p < base.length + 1),
            length_nodeOccs_lt hF hB hq (by omega : p₂ < base.length + 1)]; simp
        · rw [if_neg h1, if_neg h2, if_neg (by omega)]; try omega

/-- **The node of a readout leaf with an absorbed crossing carries the occurrences of the readout node, twice those of
the node of the crossing, and once the nodes written for it.** -/
theorem length_nodeOccs_absorb {base more : WordProgram} {p z : ℕ} {inv : Bool}
    (hws : ws = base ++ absorbNodes base p z inv ++ more) (hp : p < base.length) (hz : z < base.length) :
    (nodeOccs Cat ws q (base.length + 2)).length =
      (if base.length ≤ q ∧ q < base.length + 3 then 1 else 0) + 2 * (nodeOccs Cat ws q p).length +
        (nodeOccs Cat ws q z).length := by
  have hlen3 : (absorbNodes base p z inv).length = 3 := by cases inv <;> simp [absorbNodes]
  obtain ⟨hg0, hlt0⟩ := getD_appended (base := base) (new := absorbNodes base p z inv) (more := more) hws
    (i := 0) (by omega)
  obtain ⟨hg1, hlt1⟩ := getD_appended (base := base) (new := absorbNodes base p z inv) (more := more) hws
    (i := 1) (by omega)
  obtain ⟨hg2, hlt2⟩ := getD_appended (base := base) (new := absorbNodes base p z inv) (more := more) hws
    (i := 2) (by omega)
  cases inv
  · simp only [absorbNodes, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ,
      Nat.add_zero] at hg0 hg1 hg2 hlt0
    rw [length_nodeOccs_cat hF hB hq hlt2 hg2, length_nodeOccs_cat hF hB hq hlt1 hg1,
      length_nodeOccs_dual hF hB hq hlt0 hg0]
    by_cases h0 : base.length ≤ q ∧ q < base.length + 3
    · rw [length_nodeOccs_lt hF hB hq (by omega : p < q), length_nodeOccs_lt hF hB hq (by omega : z < q), if_pos h0]
      by_cases a0 : base.length = q
      · subst a0; simp
      · by_cases a1 : base.length + 1 = q
        · subst a1; simp
        · rw [if_neg a0, if_neg a1, if_pos (by omega)]
    · rw [if_neg h0, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; try omega
  · simp only [absorbNodes, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at hg0 hg1 hg2 hlt0
    rw [length_nodeOccs_cat hF hB hq hlt2 hg2, length_nodeOccs_cat hF hB hq hlt1 hg1,
      length_nodeOccs_dual hF hB hq hlt0 hg0]
    by_cases h0 : base.length ≤ q ∧ q < base.length + 3
    · rw [length_nodeOccs_lt hF hB hq (by omega : p < q), length_nodeOccs_lt hF hB hq (by omega : z < q), if_pos h0]
      by_cases a0 : base.length = q
      · subst a0; simp
      · by_cases a1 : base.length + 1 = q
        · subst a1; simp
        · rw [if_neg a0, if_neg a1, if_pos (by omega)]
    · rw [if_neg h0, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; try omega

mutual
/-- **A node has no occurrence at the nodes of a tree whose nodes are earlier.** -/
theorem treeQFree_of_below : ∀ (t : RTree), t.NodesBelow q → TreeQFree Cat ws q t
  | .equality cs, h => forestQFree_of_below cs h
  | .crossing _ _ _ c, h => ⟨length_nodeOccs_lt hF hB hq h.1, treeQFree_of_below c h.2⟩
  | .readout _ _ _ _, h => length_nodeOccs_lt hF hB hq h
  | .corner _, _ => trivial

theorem forestQFree_of_below : ∀ (cs : RForest), cs.NodesBelow q → ForestQFree Cat ws q cs
  | .nil, _ => trivial
  | .cons t rest, h => ⟨treeQFree_of_below t h.1, forestQFree_of_below rest h.2⟩
end

end Flat

/-! ## The normal form -/

section Norm

variable (hF : Cat.FlatCat) (hB : Backward ws) (Kt : SymPlGH.Decision.Even.Open.OpenKit) (sd : Bool)
  (hq : q < ws.length)
include hF hB Kt sd hq

mutual
/-- **The nodes written by the normal form occur at one place of the normal tree** (see the head of the file). -/
theorem norm_sites : ∀ (t : RTree) (s : WordProgram × ℕ) (b : ℕ), Backward s.1 → t.NodesBelow b →
    b ≤ s.1.length → (∀ κ ∈ t.keys, κ < s.2) → t.ReadoutsFit s.1 → (∃ more, ws = (t.norm s).2.1.1 ++ more) →
    (b ≤ q → q < s.1.length → TreeQFree Cat ws q (t.norm s).1) ∧
      (s.1.length ≤ q → q < (t.norm s).2.1.1.length → TreeQSite Cat ws q (t.norm s).1)
  | .equality cs, s, b, hBs, hb, hbs, hk, hf, hws => by
    simp only [RTree.norm] at hws ⊢
    obtain ⟨h1, h2⟩ := norm_sitesF cs s b hBs hb hbs hk hf hws
    exact ⟨fun a c => treeQFree_collapse (h1 a c), fun a c => treeQSite_collapse (h2 a c)⟩
  | .crossing key p inv c, s, b, hBs, hb, hbs, hk, hf, hws => by
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.ReadoutsFit] at hb hk hf
    have hbs' : c.NodesBelow s.1.length := RTree.nodesBelow_le hbs c hb.2
    obtain ⟨hok, hb', hk', hf', -⟩ := RTree.norm_spec Kt sd c s hBs hbs' hk.2 hf
    have hps : p < (c.norm s).2.1.1.length := lt_of_lt_of_le (lt_of_lt_of_le hb.1 hbs) hok.length_le
    obtain ⟨o₁, -, -, -, -, -⟩ := RTree.crossOn_spec Kt sd key p inv (c.norm s).1 (c.norm s).2.1 hok.backward
      hps (lt_of_lt_of_le hk.1 hok.keys) hb' hk' hf' _ rfl
    simp only [RTree.norm] at hws ⊢
    have hwsc : ∃ more, ws = (c.norm s).2.1.1 ++ more := prefix_of_grow hws.choose_spec o₁.grow
    obtain ⟨ih1, ih2⟩ := norm_sites c s b hBs hb.2 hbs hk.2 hf hwsc
    have hpq : b ≤ q → (nodeOccs Cat ws q p).length = 0 := fun h => length_nodeOccs_lt hF hB hq (by omega)
    have hlen := hok.length_le
    have hBk := hok.backward
    generalize hc' : (c.norm s).1 = c' at hb' ih1 ih2 hws
    generalize hs' : (c.norm s).2.1 = s' at hb' ih1 ih2 hws hlen hps hBk
    match c', hb', ih1, ih2, hws with
    | .equality .nil, _, _, ih2, _ =>
      simp only [RTree.crossOn]
      exact ⟨fun _ _ => trivial, fun a c => (ih2 a c).elim⟩
    | .equality (.cons u us), _, ih1, ih2, _ =>
      simp only [RTree.crossOn]
      exact ⟨fun a c => ⟨hpq a, ih1 a c⟩, fun a c => .inr ⟨hpq (by omega), ih2 a c⟩⟩
    | .corner cc, _, ih1, ih2, _ =>
      simp only [RTree.crossOn]
      exact ⟨fun a c => ⟨hpq a, ih1 a c⟩, fun a c => .inr ⟨hpq (by omega), ih2 a c⟩⟩
    | .crossing k₂ p₂ inv₂ c₂, hb', ih1, ih2, hws =>
      simp only [RTree.crossOn] at hws ⊢
      obtain ⟨more, hm⟩ := hws
      have hp₂ : p₂ < s'.1.length := hb'.1
      have hM := length_nodeOccs_merge hF hB hq hm hps hp₂
      refine ⟨fun a c => ?_, fun a c => ?_⟩
      · obtain ⟨f1, f2⟩ := ih1 a c
        refine ⟨?_, f2⟩
        rw [hM, hpq a, f1, if_neg (by omega)]
      · by_cases hlt : q < s'.1.length
        · rcases ih2 a hlt with ⟨g1, g2⟩ | ⟨g1, g2⟩
          · exact .inl ⟨by rw [hM, hpq (by omega), g1, if_neg (by omega)], g2⟩
          · exact .inr ⟨by rw [hM, hpq (by omega), g1, if_neg (by omega)], g2⟩
        · refine .inl ⟨?_, treeQFree_of_below hF hB hq c₂ (RTree.nodesBelow_le (by omega) c₂ hb'.2)⟩
          rw [hM, hpq (by omega), length_nodeOccs_lt hF hB hq (by omega : p₂ < q), if_pos ⟨by omega, c⟩]
    | .readout kr k z d, hb', ih1, ih2, hws =>
      simp only [RTree.crossOn] at hws ⊢
      obtain ⟨more, hm⟩ := hws
      have hz : z < s'.1.length := hb'
      have hA := length_nodeOccs_absorb hF hB hq (by rw [hm]) hps hz
      have hlen3 : (absorbNodes s'.1 p z inv).length = 3 := by cases inv <;> simp [absorbNodes]
      refine ⟨fun a c => ?_, fun a c => ?_⟩
      · show (nodeOccs Cat ws q (s'.1.length + 2)).length = 0
        have f1 : (nodeOccs Cat ws q z).length = 0 := ih1 a c
        rw [hA, hpq a, f1, if_neg (by omega)]
      · show (nodeOccs Cat ws q (s'.1.length + 2)).length = 1
        simp only [List.length_append, hlen3] at c
        by_cases hlt : q < s'.1.length
        · have g1 : (nodeOccs Cat ws q z).length = 1 := ih2 a hlt
          rw [hA, hpq (by omega), g1, if_neg (by omega)]
        · rw [hA, hpq (by omega), length_nodeOccs_lt hF hB hq (by omega : z < q), if_pos ⟨by omega, c⟩]
  | .readout _ _ _ _, s, b, _, hb, hbs, _, _, _ => by
    simp only [RTree.norm]
    simp only [RTree.NodesBelow] at hb
    exact ⟨fun a _ => length_nodeOccs_lt hF hB hq (by omega), fun a c => by omega⟩
  | .corner _, s, _, _, _, _, _, _, _ => by
    simp only [RTree.norm]
    exact ⟨fun _ _ => trivial, fun a c => by omega⟩

/-- **The nodes written by the normal form of the further legs of an equality tensor occur at one place of their
normal trees.** -/
theorem norm_sitesF : ∀ (cs : RForest) (s : WordProgram × ℕ) (b : ℕ), Backward s.1 → cs.NodesBelow b →
    b ≤ s.1.length → (∀ κ ∈ cs.keys, κ < s.2) → RTree.ReadoutsFit s.1 (.equality cs) →
    (∃ more, ws = (cs.norm s).2.1.1 ++ more) →
    (b ≤ q → q < s.1.length → ListQFree Cat ws q (cs.norm s).1) ∧
      (s.1.length ≤ q → q < (cs.norm s).2.1.1.length → ListQSite Cat ws q (cs.norm s).1)
  | .nil, s, _, _, _, _, _, _, _ => by
    simp only [RForest.norm]
    exact ⟨fun _ _ u hu => by simp at hu, fun a c => by omega⟩
  | .cons t rest, s, b, hBs, hb, hbs, hk, hf, hws => by
    simp only [RForest.NodesBelow, RForest.keys, List.mem_append] at hb hk
    have hf₁ : t.ReadoutsFit s.1 := hf.1
    have hf₂ : RTree.ReadoutsFit s.1 (.equality rest) := hf.2
    have hbt : t.NodesBelow s.1.length := RTree.nodesBelow_le hbs t hb.1
    have hbr : rest.NodesBelow s.1.length := RForest.nodesBelow_le hbs rest hb.2
    obtain ⟨hok, hb', -, -, -⟩ := RTree.norm_spec Kt sd t s hBs hbt (fun κ h => hk κ (.inl h)) hf₁
    obtain ⟨hok₂, -, -, -, -⟩ := RForest.norm_spec Kt sd rest (t.norm s).2.1 hok.backward
      (RForest.nodesBelow_le hok.length_le rest hbr)
      (fun κ h => lt_of_lt_of_le (hk κ (.inr h)) hok.keys) (hok.fitF hBs hbr hf₂)
    simp only [RForest.norm] at hws ⊢
    have hl1 := hok.length_le
    have hl2 := hok₂.length_le
    obtain ⟨a1, a2⟩ := norm_sites t s b hBs hb.1 hbs (fun κ h => hk κ (.inl h)) hf₁
      (prefix_of_grow hws.choose_spec hok₂.grow)
    obtain ⟨b1, b2⟩ := norm_sitesF rest (t.norm s).2.1 b hok.backward hb.2 (le_trans hbs hl1)
      (fun κ h => lt_of_lt_of_le (hk κ (.inr h)) hok.keys) (hok.fitF hBs hbr hf₂) hws
    refine ⟨fun a c => listQFree_append (listQFree_spliceOne (a1 a c)) (b1 a (by omega)), fun a c => ?_⟩
    by_cases hlt : q < (t.norm s).2.1.1.length
    · exact listQSite_append (.inl ⟨listQSite_spliceOne (a2 a hlt), b1 (by omega) hlt⟩)
    · exact listQSite_append (.inr ⟨listQFree_spliceOne (treeQFree_of_below hF hB hq _
        (RTree.nodesBelow_le (by omega) _ hb')), b2 (by omega) c⟩)
end

end Norm

/-! ## The ports of the items -/

mutual
/-- **The items of a tree with no occurrence of `q` at its nodes carry none in their ports.** -/
theorem ports_free_of_treeQFree : ∀ (t : RTree) (l : List Item), TreeQFree Cat ws q t → t.items = some l →
    ∀ w ∈ Cat.ports ws l, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = []
  | .equality cs, l, h, hl => ports_free_of_forestQFree cs l h hl
  | .crossing _ p inv c, l, h, hl => by
    simp only [RTree.items] at hl
    obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.mp hl
    have ih := ports_free_of_treeQFree c l' h.2 h'
    have hp : ∀ v : Bool, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, v) = [] := fun v => by
      rw [portOccs_eq_nil_iff_false]; exact List.length_eq_zero_iff.mp h.1
    intro w hw
    rw [ports_crossingItems] at hw
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with (rfl | hw) | rfl
    · exact hp _
    · exact ih w hw
    · exact hp _
  | .readout _ _ z _, l, h, hl => by
    simp only [RTree.items, Option.some.injEq] at hl
    subst hl
    intro w hw
    simp only [PlusCatalogue.ports, PlusCatalogue.itemPorts, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_singleton] at hw
    subst hw
    exact List.length_eq_zero_iff.mp h
  | .corner _, l, _, hl => by simp [RTree.items] at hl

theorem ports_free_of_forestQFree : ∀ (cs : RForest) (l : List Item), ForestQFree Cat ws q cs → cs.items = some l →
    ∀ w ∈ Cat.ports ws l, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = []
  | .nil, l, _, hl => by
    simp only [RForest.items, Option.some.injEq] at hl
    subst hl; intro w hw; simp [PlusCatalogue.ports] at hw
  | .cons t rest, l, h, hl => by
    simp only [RForest.items] at hl
    obtain ⟨lt, ht, h'⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨lr, hr, rfl⟩ := Option.map_eq_some_iff.mp h'
    intro w hw
    simp only [PlusCatalogue.ports, List.flatMap_append, List.mem_append] at hw
    rcases hw with hw | hw
    · exact ports_free_of_treeQFree t lt h.1 ht w hw
    · exact ports_free_of_forestQFree rest lr h.2 hr w hw
end

/-- The duals of the items of a tree with no occurrence of `q` at its nodes carry none in their ports. -/
theorem dualPorts_free_of_treeQFree {t : RTree} {l : List Item} (h : TreeQFree Cat ws q t) (hl : t.items = some l) :
    ∀ w ∈ Cat.ports ws (dualItems l), portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = [] := by
  rw [ports_dualItems_of_nodes l (RTree.items_allNodes _ l hl)]
  intro w hw
  simp only [dualPorts, List.mem_map, List.mem_reverse] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  have := ports_free_of_treeQFree t l h hl v hv
  rw [portOccs_eq_nil_iff_false] at this ⊢; exact this


/-! ## The ports of the items of a tree with one place of `q` -/

variable (Cat ws) in
/-- **The node `q` occurs in a list of ports at one place**: in the two sides of the node `P` of one crossing, once
in each, or in the port of one node `z`, once; no other port carries `q`. -/
def PortSite (q : ℕ) (L : List (ℕ × Bool)) : Prop :=
  (∃ (A B C : List (ℕ × Bool)) (p : ℕ) (inv : Bool),
      L = A ++ (Cat.flatAddr ws p, !inv) :: (B ++ (Cat.flatAddr ws p, inv) :: C) ∧ (nodeOccs Cat ws q p).length = 1 ∧
      ∀ w ∈ A ++ B ++ C, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = []) ∨
  (∃ (A C : List (ℕ × Bool)) (z : ℕ) (v : Bool), L = A ++ (Cat.flatAddr ws z, v) :: C ∧
      (nodeOccs Cat ws q z).length = 1 ∧ ∀ w ∈ A ++ C, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = [])

theorem PortSite.append_left {L₀ L : List (ℕ × Bool)}
    (h₀ : ∀ w ∈ L₀, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = []) (h : PortSite Cat ws q L) :
    PortSite Cat ws q (L₀ ++ L) := by
  rcases h with ⟨A, B, C, p, inv, rfl, h1, h2⟩ | ⟨A, C, z, v, rfl, h1, h2⟩
  · refine .inl ⟨L₀ ++ A, B, C, p, inv, by simp, h1, fun w hw => ?_⟩
    by_cases hw0 : w ∈ L₀
    · exact h₀ w hw0
    · exact h2 w (by simp only [List.mem_append] at hw ⊢; tauto)
  · refine .inr ⟨L₀ ++ A, C, z, v, by simp, h1, fun w hw => ?_⟩
    by_cases hw0 : w ∈ L₀
    · exact h₀ w hw0
    · exact h2 w (by simp only [List.mem_append] at hw ⊢; tauto)

theorem PortSite.append_right {L L₀ : List (ℕ × Bool)}
    (h₀ : ∀ w ∈ L₀, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = []) (h : PortSite Cat ws q L) :
    PortSite Cat ws q (L ++ L₀) := by
  rcases h with ⟨A, B, C, p, inv, rfl, h1, h2⟩ | ⟨A, C, z, v, rfl, h1, h2⟩
  · refine .inl ⟨A, B, C ++ L₀, p, inv, by simp, h1, fun w hw => ?_⟩
    by_cases hw0 : w ∈ L₀
    · exact h₀ w hw0
    · exact h2 w (by simp only [List.mem_append] at hw ⊢; tauto)
  · refine .inr ⟨A, C ++ L₀, z, v, by simp, h1, fun w hw => ?_⟩
    by_cases hw0 : w ∈ L₀
    · exact h₀ w hw0
    · exact h2 w (by simp only [List.mem_append] at hw ⊢; tauto)

theorem dualPorts_append_cons (A : List (ℕ × Bool)) (w : ℕ × Bool) (C : List (ℕ × Bool)) :
    dualPorts (A ++ w :: C) = dualPorts C ++ (w.1, !w.2) :: dualPorts A := by
  simp [dualPorts]

theorem free_dualPorts {L : List (ℕ × Bool)} (h : ∀ w ∈ L, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = []) :
    ∀ w ∈ dualPorts L, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w = [] := by
  intro w hw
  simp only [dualPorts, List.mem_map, List.mem_reverse] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  have := h v hv
  rw [portOccs_eq_nil_iff_false] at this ⊢; exact this

/-- **A place of `q` in a list of ports is one in its dual.** -/
theorem PortSite.dual {L : List (ℕ × Bool)} (h : PortSite Cat ws q L) : PortSite Cat ws q (dualPorts L) := by
  rcases h with ⟨A, B, C, p, inv, rfl, h1, h2⟩ | ⟨A, C, z, v, rfl, h1, h2⟩
  · have fA := free_dualPorts (L := A) fun w hw => h2 w (by simp [hw])
    have fB := free_dualPorts (L := B) fun w hw => h2 w (by simp [hw])
    have fC := free_dualPorts (L := C) fun w hw => h2 w (by simp [hw])
    refine .inl ⟨dualPorts C, dualPorts B, dualPorts A, p, inv, ?_, h1, fun w hw => ?_⟩
    · rw [dualPorts_append_cons, dualPorts_append_cons]; simp
    · simp only [List.mem_append] at hw
      rcases hw with (hw | hw) | hw
      · exact fC w hw
      · exact fB w hw
      · exact fA w hw
  · have fA := free_dualPorts (L := A) fun w hw => h2 w (by simp [hw])
    have fC := free_dualPorts (L := C) fun w hw => h2 w (by simp [hw])
    refine .inr ⟨dualPorts C, dualPorts A, z, !v, by rw [dualPorts_append_cons], h1, fun w hw => ?_⟩
    simp only [List.mem_append] at hw
    rcases hw with hw | hw
    · exact fC w hw
    · exact fA w hw

theorem ports_crossingItems' (p : ℕ) (inv : Bool) (l : List Item) :
    Cat.ports ws (if inv then Item.node p false :: l ++ [Item.node p true] else Item.node p true :: l ++ [Item.node p false]) =
      [] ++ (Cat.flatAddr ws p, !inv) :: (Cat.ports ws l ++ (Cat.flatAddr ws p, inv) :: []) := by
  rw [ports_crossingItems]; simp

mutual
/-- **The items of a tree with one place of `q` carry `q` in their ports at one place.** -/
theorem portSite_of_treeQSite : ∀ (t : RTree) (l : List Item), TreeQSite Cat ws q t → t.items = some l →
    PortSite Cat ws q (Cat.ports ws l)
  | .equality cs, l, h, hl => portSite_of_forestQSite cs l h hl
  | .crossing _ p inv c, l, h, hl => by
    simp only [RTree.items] at hl
    obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.mp hl
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine .inl ⟨[], Cat.ports ws l', [], p, inv, ports_crossingItems' p inv l', h1, fun w hw => ?_⟩
      simp only [List.nil_append, List.append_nil] at hw
      exact ports_free_of_treeQFree c l' h2 h' w hw
    · have hp : ∀ v : Bool, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) (Cat.flatAddr ws p, v) = [] := fun v => by
        rw [portOccs_eq_nil_iff_false]; exact List.length_eq_zero_iff.mp h1
      rw [ports_crossingItems]
      refine PortSite.append_right (fun w hw => ?_) (PortSite.append_left (fun w hw => ?_)
        (portSite_of_treeQSite c l' h2 h'))
      · simp only [List.mem_singleton] at hw; subst hw; exact hp _
      · simp only [List.mem_singleton] at hw; subst hw; exact hp _
  | .readout _ _ z _, l, h, hl => by
    simp only [RTree.items, Option.some.injEq] at hl
    subst hl
    exact .inr ⟨[], [], z, false, by simp [PlusCatalogue.ports, PlusCatalogue.itemPorts], h, fun w hw => by simp at hw⟩
  | .corner _, l, h, _ => h.elim

theorem portSite_of_forestQSite : ∀ (cs : RForest) (l : List Item), ForestQSite Cat ws q cs → cs.items = some l →
    PortSite Cat ws q (Cat.ports ws l)
  | .nil, _, h, _ => h.elim
  | .cons t rest, l, h, hl => by
    simp only [RForest.items] at hl
    obtain ⟨lt, ht, h'⟩ := Option.bind_eq_some_iff.mp hl
    obtain ⟨lr, hr, rfl⟩ := Option.map_eq_some_iff.mp h'
    have e : Cat.ports ws (lt ++ lr) = Cat.ports ws lt ++ Cat.ports ws lr := by simp [PlusCatalogue.ports]
    rw [e]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact PortSite.append_right (ports_free_of_forestQFree rest lr h2 hr) (portSite_of_treeQSite t lt h1 ht)
    · exact PortSite.append_left (ports_free_of_treeQFree t lt h1 ht) (portSite_of_forestQSite rest lr h2 hr)
end

/-- **The duals of the items of a tree with one place of `q` carry `q` in their ports at one place.** -/
theorem dualPortSite_of_treeQSite {t : RTree} {l : List Item} (h : TreeQSite Cat ws q t) (hl : t.items = some l) :
    PortSite Cat ws q (Cat.ports ws (dualItems l)) := by
  rw [ports_dualItems_of_nodes l (RTree.items_allNodes _ l hl)]
  exact (portSite_of_treeQSite t l h hl).dual

end SymPlGH.Paper.Section14Record
