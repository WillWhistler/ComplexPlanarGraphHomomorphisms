module

public import SymPlGH.Evaluation.Odd.Record.Entry
public import SymPlGH.Evaluation.Odd.Record.ReadPass
public import SymPlGH.Evaluation.Odd.Record.RootCoefficient
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Constant

/-!
# The tree maps of Theorem 15.20

A tree map into a string `T` is a map composed along a plane rooted tree: at each node stands a realisable map of
bounded size, completed as in Section 13; each edge is the wire with one renumbering; the root edge is cut by `h`; the
points of each node are the ends of the letters of `T` that it emits, in the order along the boundary of a disc that
contains the tree. The set of the points of a node is its cluster.

Over a record datum the realisable maps are the values of the gadgets, the plane expressions over the signature of the
datum (its coupons, a cup and a cap for every letter), with every composition, tensor product and contraction; their
completions are the terms of the record calculus, the wire being carried along every expression. A node of bounded
size `N` is a state expression on a word of at most `N` letters, of any size inside. A tree of such nodes
(`PrintedTree`) is built by placing a node, inserting a node in a gap of the word of a tree (the wire of the new edge
passes the letters before the gap), reading a letter, and juxtaposing two trees. A tree map (`PrintedTreeMap`) is such
a tree read at every position, with its labels (the renumberings) and the root edge cut by `h`, that is with top
label one.

* `PrintedTree`, `PrintedTree.toExpr`, `PrintedTree.clusters`: the trees of realisable nodes, their maps and the
  clusters of their nodes;
* `PrintedTree.tokens`: the tree with its tensors as a token word, the clusters first (`PrintedTree.clustersProgram`
  reads them back);
* `PrintedTree.ofFlat`: the trees of state coupons, `Bend.IsFlatTreeState`, are trees of realisable nodes;
* `PrintedTreeMap`: the tree maps of Theorem 15.20.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)

section Trees

variable {n : ℕ}

/-- **The trees of realisable nodes of bounded size** (Theorem 15.20): a realisable node, a state expression on a word
of at most `N` letters; a node inserted in a gap of the word of a tree; a reader on one letter; and the juxtaposition
of two trees. -/
inductive PrintedTree (S : CouponSignature n) (N : ℕ) : List (Fin n) → Type
  | node {w : List (Fin n)} (e : Expr S [] w) (hw : w.length ≤ N) : PrintedTree S N w
  | insert {l r w : List (Fin n)} (s : PrintedTree S N (l ++ [] ++ r)) (e : Expr S [] w) (hw : w.length ≤ N) :
      PrintedTree S N (l ++ w ++ r)
  | read {l r : List (Fin n)} {a : Fin n} (s : PrintedTree S N (l ++ [a] ++ r)) : PrintedTree S N (l ++ [a] ++ r)
  | juxtapose {w w' : List (Fin n)} (s : PrintedTree S N w) (s' : PrintedTree S N w') : PrintedTree S N (w ++ w')

namespace PrintedTree

variable {S : CouponSignature n} {N : ℕ}

/-- **The map of a tree**: the nodes composed along the tree. -/
def toExpr : ∀ {w : List (Fin n)}, PrintedTree S N w → Expr S [] w
  | _, node e _ => e
  | _, insert (l := l) (r := r) s e _ => Expr.comp s.toExpr (Expr.tensor (Expr.tensor (Expr.id l) e) (Expr.id r))
  | _, read (l := l) (r := r) (a := a) s =>
      Expr.comp s.toExpr (Expr.tensor (Expr.tensor (Expr.id l) (Expr.read a)) (Expr.id r))
  | _, juxtapose s s' => Expr.tensor s.toExpr s'.toExpr

/-- **The clusters of the nodes of a tree**: for every node, in the order of the nodes, the positions of its letters in
the word of the tree. An inserted node takes the positions of the gap, the later positions moving by its length. -/
def clusters : ∀ {w : List (Fin n)}, PrintedTree S N w → List (List ℕ)
  | _, node (w := w) _ _ => [List.range w.length]
  | _, insert (l := l) (w := w) s _ _ =>
      s.clusters.map (List.map fun q => if l.length ≤ q then q + w.length else q) ++
        [(List.range w.length).map (l.length + ·)]
  | _, read s => s.clusters
  | _, juxtapose (w := w) s s' => s.clusters ++ s'.clusters.map (List.map (· + w.length))

/-- **The clusters cover every position of the word once.** -/
theorem clusters_flatten_perm : ∀ {w : List (Fin n)} (t : PrintedTree S N w),
    t.clusters.flatten.Perm (List.range w.length)
  | _, node _ _ => by simp [clusters]
  | _, insert (l := l) (r := r) (w := w) s _ _ => by
      have ih := clusters_flatten_perm s
      simp only [List.length_append, List.length_nil, Nat.add_zero] at ih
      simp only [clusters, List.flatten_append, List.flatten_singleton, ← List.map_flatten, List.length_append]
      have hf : (List.range (l.length + r.length)).map (fun q => if l.length ≤ q then q + w.length else q) =
          List.range l.length ++ (List.range r.length).map (l.length + w.length + ·) := by
        rw [List.range_add, List.map_append, List.map_map]
        congr 1
        · conv_rhs => rw [← List.map_id (List.range l.length)]
          refine List.map_congr_left fun q hq => ?_
          have := List.mem_range.1 hq
          simp [show ¬ l.length ≤ q by omega]
        · refine List.map_congr_left fun q _ => ?_
          simp only [Function.comp_apply, show l.length ≤ l.length + q by omega, ite_true]
          omega
      have e1 := (ih.map fun q => if l.length ≤ q then q + w.length else q)
      rw [hf] at e1
      refine (e1.append_right _).trans ?_
      rw [List.range_add, List.range_add, List.append_assoc, List.append_assoc]
      refine List.Perm.append_left _ ?_
      exact List.perm_append_comm
  | _, read s => clusters_flatten_perm s
  | _, juxtapose (w := w) (w' := w') s s' => by
      simp only [clusters, List.flatten_append, ← List.map_flatten, List.length_append]
      rw [List.range_add]
      refine (clusters_flatten_perm s).append ?_
      have h := (clusters_flatten_perm s').map (· + w.length)
      refine h.trans ?_
      rw [List.map_congr_left fun q _ => Nat.add_comm q w.length]

/-- **The tree as a token word**, in prefix form: a node `(17, [m, t])` followed by the `t` tokens of its expression on
`m` letters; an insertion `(18, [|l|, m, t])` followed by the tokens of the inserted node and the word of the tree; a
reader `(19, [|l|, a])` followed by the word of the tree; a juxtaposition `(20, [t])` followed by the `t` tokens of the
left tree and the word of the right one. -/
def treeWord : ∀ {w : List (Fin n)}, PrintedTree S N w → List ExprToken
  | _, node (w := w) e _ => (17, [w.length, e.tokens.length]) :: e.tokens
  | _, insert (l := l) (w := w) s e _ => (18, [l.length, w.length, e.tokens.length]) :: (e.tokens ++ s.treeWord)
  | _, read (l := l) (a := a) s => (19, [l.length, a.val]) :: s.treeWord
  | _, juxtapose s s' => (20, [s.treeWord.length]) :: (s.treeWord ++ s'.treeWord)

/-- **The tree with its tensors as a token word**: the clusters `(16, c)` first, then the word of the tree. -/
def tokens {w : List (Fin n)} (t : PrintedTree S N w) : List ExprToken :=
  t.clusters.map (fun c => (16, c)) ++ t.treeWord

theorem tag_le_of_mem_exprTokens : ∀ {u v : List (Fin n)} (e : Expr S u v), ∀ tk ∈ e.tokens, tk.1 ≤ 4
  | _, _, .coupon _, tk, h => by simp [Expr.tokens] at h; subst h; simp
  | _, _, .id _, tk, h => by simp [Expr.tokens] at h; subst h; simp
  | _, _, .read _, tk, h => by simp [Expr.tokens] at h; subst h; simp
  | _, _, .comp f g, tk, h => by
      simp only [Expr.tokens, List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · exact tag_le_of_mem_exprTokens f tk h
      · exact tag_le_of_mem_exprTokens g tk h
      · subst h; simp
  | _, _, .tensor f g, tk, h => by
      simp only [Expr.tokens, List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · exact tag_le_of_mem_exprTokens f tk h
      · exact tag_le_of_mem_exprTokens g tk h
      · subst h; simp

/-- The tokens of the word of a tree are not cluster tokens. -/
theorem tag_ne_of_mem_treeWord : ∀ {w : List (Fin n)} (t : PrintedTree S N w), ∀ tk ∈ t.treeWord, tk.1 ≠ 16
  | _, node e _, tk, h => by
      simp only [treeWord, List.mem_cons] at h
      rcases h with h | h
      · subst h; simp
      · have := tag_le_of_mem_exprTokens e tk h; omega
  | _, insert s e _, tk, h => by
      simp only [treeWord, List.mem_cons, List.mem_append] at h
      rcases h with h | h | h
      · subst h; simp
      · have := tag_le_of_mem_exprTokens e tk h; omega
      · exact tag_ne_of_mem_treeWord s tk h
  | _, read s, tk, h => by
      simp only [treeWord, List.mem_cons] at h
      rcases h with h | h
      · subst h; simp
      · exact tag_ne_of_mem_treeWord s tk h
  | _, juxtapose s s', tk, h => by
      simp only [treeWord, List.mem_cons, List.mem_append] at h
      rcases h with h | h | h
      · subst h; simp
      · exact tag_ne_of_mem_treeWord s tk h
      · exact tag_ne_of_mem_treeWord s' tk h

/-- The clusters are the payloads of the cluster tokens. -/
theorem clusters_of_tokens {w : List (Fin n)} (t : PrintedTree S N w) :
    (t.tokens.filter fun tk => decide (tk.1 = 16)).map Prod.snd = t.clusters := by
  unfold tokens
  rw [List.filter_append]
  have h2 : t.treeWord.filter (fun tk => decide (tk.1 = 16)) = [] :=
    List.filter_eq_nil_iff.2 fun tk h => by simpa using tag_ne_of_mem_treeWord t tk h
  rw [h2, List.append_nil, List.filter_map]
  have h1 : (List.filter ((fun tk : ExprToken => decide (tk.1 = 16)) ∘ fun c => (16, c)) t.clusters) = t.clusters :=
    List.filter_eq_self.2 fun c _ => by simp
  rw [h1, List.map_map]
  exact List.map_id' _ ▸ rfl

/-- **The clusters read from the token word of a tree**, as a program. -/
def clustersProgram : Program (List ExprToken) (List (List ℕ)) tokensBits
    (listBitEncoding (listBitEncoding natBitEncoding)) :=
  (mapFramedList (projectSecond natBitEncoding (listBitEncoding natBitEncoding))).comp
    (filterFramedList (equal.comp ((projectFirst natBitEncoding (listBitEncoding natBitEncoding)).fanout
      (constant (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) natBitEncoding 16))))

theorem clustersProgram_run {w : List (Fin n)} (t : PrintedTree S N w) :
    clustersProgram.run t.tokens = t.clusters := by
  rw [← clusters_of_tokens t]
  unfold clustersProgram
  erw [Program.comp_run, filterFramedList_run, mapFramedList_run]
  congr 1

end PrintedTree

/-- **The trees of state coupons are trees of realisable nodes**, when every coupon has at most `N` outputs: every tree
state without grows is the map of a tree of realisable nodes. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.Bend.IsFlatTreeState.exists_printedTree {S : CouponSignature n} {N : ℕ}
    (hN : ∀ k, (S.output k).length ≤ N) {w : List (Fin n)} {t : Expr S [] w} (ht : Bend.IsFlatTreeState t) :
    ∃ p : PrintedTree S N w, p.toExpr = t := by
  induction ht with
  | state k h => exact ⟨.node (h ▸ Expr.coupon k) (hN k), rfl⟩
  | insert s k h _ ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨.insert p _ (hN k), by rw [PrintedTree.toExpr, hp]⟩
  | read s _ ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨.read p, by rw [PrintedTree.toExpr, hp]⟩
  | juxtapose s s' _ _ ih ih' =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨p', hp'⟩ := ih'
      exact ⟨.juxtapose p p', by rw [PrintedTree.toExpr, hp, hp']⟩

end Trees

variable {L : ExactFieldPresentation}

/-- **A tree map into the string of a word** (Theorem 15.20): a tree of realisable nodes of size at most `N` on the
word, read at every position, with the renumberings of its edges as labels and the root edge cut by `h`, that is with
top label one. -/
structure PrintedTreeMap (R : RecordDatum L) (N : ℕ) (word : List (Fin R.letters)) where
  tree : PrintedTree R.signature N word
  labels : Expr.Labels R.Perms R.readerCount (Bend.readAll tree.toExpr)
  top : R.topLabel (Bend.readAll tree.toExpr) labels = 1

namespace PrintedTreeMap

variable {R : RecordDatum L} {N : ℕ} {word : List (Fin R.letters)}

/-- The map of a tree map: its tree read at every position. -/
def treeExpr (u : PrintedTreeMap R N word) : Expr R.signature [] word := Bend.readAll u.tree.toExpr

/-- **The tree maps of the trees of state coupons**, when every coupon has at most `N` outputs. -/
theorem exists_ofFlat (hN : ∀ k, (R.signature.output k).length ≤ N) (t : Expr R.signature [] word)
    (ht : Bend.IsFlatTreeState t) (ℓ : Expr.Labels R.Perms R.readerCount (Bend.readAll t))
    (h1 : R.topLabel (Bend.readAll t) ℓ = 1) :
    ∃ u : PrintedTreeMap R N word, u.tree.toExpr = t ∧ HEq u.labels ℓ := by
  obtain ⟨p, hp⟩ := ht.exists_printedTree hN
  subst hp
  exact ⟨⟨p, ℓ, h1⟩, rfl, HEq.rfl⟩

end PrintedTreeMap

end SymPlGH.Paper.EntryForm
