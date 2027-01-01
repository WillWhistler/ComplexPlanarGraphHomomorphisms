module

public import SymPlGH.Paper.Section14RecordWiringRunRows
public import SymPlGH.Paper.Section14RecordMoveWLP
public import SymPlGH.Paper.Section14RecordNormRecGaps

/-!
# Every concatenation and every dual is written for items consecutive in a round (Lemma 14.39 (b))

A node of the program is read down to the nodes it was written from (`WReads ws N q L`): a node stands for itself,
read forwards; a concatenation written at or after `N` reads the nodes of its two children one after the other; a dual
written at or after `N` reads those of its child backwards, each turned (`wlpDualPairs`). A concatenation or a dual
is read through its children (`WUnfolds`).

A list of nodes with their orientation is *consecutive in a round* of a record (`Record.ItemsConsecutive`) when it
is an interval of the reading of a face, each item read as its node with the orientation in which it reads it
(`Record.wlpItemPair`), or the dual of such an interval.

`Record.NodesConsecutive Cat K r r'`: the program of `r'` is written after that of `r`, and there are records `ss`
of the diagram between them (each keeping the runs of the diagram, `PlusRunInvW`, reached from `r` by a row of steps of
the wiring record, `Record.RunRow`, its program a prefix of that of `r'`) such that every concatenation and
every dual written from `r` to `r'` reads, through its children, nodes that are consecutive in a round of `r`, of one
of the records `ss`, or of `r'`. It composes (`Record.NodesConsecutive.trans`) and holds when no node is written
(`Record.NodesConsecutive.of_length`).

`MoveSpecNodes kind op`: on a record of the run where the move applies, every concatenation and every dual that the
move writes is written for consecutive items. When every move is one, so are any two consecutive records of the run of
Lemma 14.23 (`runMoves_nodes`, `Section14Pieces.records_nodes`, `Section14Concrete.records_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-! ## The nodes a node is written from -/

/-- **The nodes that a node reads** (Lemma 14.39 (b)): a node reads itself, forwards; a concatenation written at or
after `N` reads what its two children read, one after the other; a dual written at or after `N` reads what its child
reads, backwards and each turned. -/
inductive WReads (ws : WordProgram) (N : ℕ) : ℕ → List (ℕ × Bool) → Prop
  | atom (q : ℕ) : WReads ws N q [(q, false)]
  | cat {q a b : ℕ} {La Lb : List (ℕ × Bool)} (hq : N ≤ q) (h : ws.getD q .empty = .cat a b) (ha : WReads ws N a La)
      (hb : WReads ws N b Lb) : WReads ws N q (La ++ Lb)
  | dual {q a : ℕ} {La : List (ℕ × Bool)} (hq : N ≤ q) (h : ws.getD q .empty = .dual a) (ha : WReads ws N a La) :
      WReads ws N q (wlpDualPairs La)

/-- **A concatenation or a dual read through its children**: what its children read, one after the other for a
concatenation, backwards and each turned for a dual. -/
def WUnfolds (ws : WordProgram) (N q : ℕ) (L : List (ℕ × Bool)) : Prop :=
  (∃ a b La Lb, ws.getD q .empty = .cat a b ∧ WReads ws N a La ∧ WReads ws N b Lb ∧ L = La ++ Lb) ∨
    (∃ a La, ws.getD q .empty = .dual a ∧ WReads ws N a La ∧ L = wlpDualPairs La)

/-- **Nodes consecutive in a round** of a record: an interval of the reading of one of its faces, each item read as its
node with its orientation, or the dual of such an interval. -/
def Record.ItemsConsecutive (s : Record) (L : List (ℕ × Bool)) : Prop :=
  ∃ f ∈ s.faces, L <:+: (Record.faceReading f).map s.wlpItemPair ∨
    wlpDualPairs L <:+: (Record.faceReading f).map s.wlpItemPair

/-- The node at `q` is a concatenation or a dual. -/
def IsCatOrDual (ws : WordProgram) (q : ℕ) : Prop :=
  (∃ a b, ws.getD q .empty = .cat a b) ∨ ∃ a, ws.getD q .empty = .dual a

/-! ## The rounds of the intermediate diagrams of the operations -/

mutual
/-- **The contour of a tree, its items read as nodes**: the near side of a crossing against its passage, the far side
with it, a readout leaf forwards; a corner leaf is a break (`inr`). -/
def RTree.contourPairs : RTree → List ((ℕ × Bool) ⊕ ℕ)
  | .equality cs => cs.contourPairs
  | .crossing _ p inv c => .inl (p, !inv) :: (c.contourPairs ++ [.inl (p, inv)])
  | .readout _ _ p _ => [.inl (p, false)]
  | .corner c => [.inr c]

/-- The contour of a forest. -/
def RForest.contourPairs : RForest → List ((ℕ × Bool) ⊕ ℕ)
  | .nil => []
  | .cons t rest => t.contourPairs ++ rest.contourPairs
end

/-- **One operation of Table 20 on a tree**, at any place of it, the nodes of the program `ws` written at or after
`N`: the tree seen from another corner (`RTree.rerootIn`); a crossing moved across the equality tensor below it (a
crossing by its node, with its passage, on every further leg; with no further leg the crossing is removed); two
crossings on a branch merged into a crossing by a node reading their far sides, the inner one first, or, both against
their passages, into a crossing against its passage by a node reading their near sides, the outer one first; a
crossing absorbed into the readout leaf below it, into a readout
leaf by a node reading the near side, the readout and the far side; a crossing by the inverse passage of a node given
as the crossing by its dual (the dual of a node is written when the first crossing by it is made); a tree attached at
the end of a branch below the crossing on it (a readout carried past a corner after the crossings already made,
Lemma 14.12); and the two steps of the normal form that change no value: an equality tensor with two legs removed,
and an equality tensor at a further leg of an equality tensor merged into it (the normal form of the trees, Section 14).
-/
inductive RTree.TableStep (ws : WordProgram) (N : ℕ) : RTree → RTree → Prop
  | reroot (b k : ℕ) (t H : RTree) : RTree.TableStep ws N t (t.rerootIn b k H)
  | moveDown (k p : ℕ) (inv : Bool) (ts : List RTree) (ks : List ℕ) (hk : ks.length = ts.length) :
      RTree.TableStep ws N (.crossing k p inv (.equality (RForest.ofTrees ts)))
        (.equality (RForest.ofTrees (List.zipWith (fun k' t => RTree.crossing k' p inv t) ks ts)))
  | merge (k₁ p₁ k₂ p₂ k P : ℕ) (inv₁ inv₂ : Bool) (c : RTree) (hP : WReads ws N P [(p₂, inv₂), (p₁, inv₁)]) :
      RTree.TableStep ws N (.crossing k₁ p₁ inv₁ (.crossing k₂ p₂ inv₂ c)) (.crossing k P false c)
  | absorb (k p : ℕ) (inv : Bool) (kr k' z d kn Z : ℕ) (hZ : WReads ws N Z [(p, !inv), (z, false), (p, inv)]) :
      RTree.TableStep ws N (.crossing k p inv (.readout kr k' z d)) (.readout kn k' Z (d + 1))
  | dualize (k p k' n : ℕ) (c : RTree) (hn : WReads ws N n [(p, true)]) :
      RTree.TableStep ws N (.crossing k p true c) (.crossing k' n false c)
  | nest (l₁ l₂ : List RTree) (k p : ℕ) (inv : Bool) (c : RTree) :
      RTree.TableStep ws N (.equality (RForest.ofTrees (l₁ ++ .crossing k p inv (.equality .nil) :: c :: l₂)))
        (.equality (RForest.ofTrees (l₁ ++ .crossing k p inv c :: l₂)))
  | under (k p : ℕ) (inv : Bool) {c c' : RTree} (h : RTree.TableStep ws N c c') :
      RTree.TableStep ws N (.crossing k p inv c) (.crossing k p inv c')
  | leg (l₁ l₂ : List RTree) {t t' : RTree} (h : RTree.TableStep ws N t t') :
      RTree.TableStep ws N (.equality (RForest.ofTrees (l₁ ++ t :: l₂))) (.equality (RForest.ofTrees (l₁ ++ t' :: l₂)))
  | mergeInv (k₁ p₁ k₂ p₂ k P : ℕ) (c : RTree) (hP : WReads ws N P [(p₁, false), (p₂, false)]) :
      RTree.TableStep ws N (.crossing k₁ p₁ true (.crossing k₂ p₂ true c)) (.crossing k P true c)
  | collapse (t : RTree) : RTree.TableStep ws N (.equality (RForest.ofTrees [t])) t
  | splice (l₁ m l₂ : List RTree) :
      RTree.TableStep ws N (.equality (RForest.ofTrees (l₁ ++ .equality (RForest.ofTrees m) :: l₂)))
        (.equality (RForest.ofTrees (l₁ ++ m ++ l₂)))

/-- **A tree of the diagram at a record**: a tree of the record, or trees of the diagram joined by an equality tensor
(the closed tree of a doubled leaf: its tree with the graft that the shaded bigon attaches at the branch of its corner,
Lemma 14.12 (b), the hanging trees of the graft joined by equality tensors). -/
inductive Record.DiagramTree (s : Record) : RTree → Prop
  | tree {t : RTree} (h : t ∈ s.rtrees) : s.DiagramTree t
  | join (ts : List RTree) (h : ∀ v ∈ ts, s.DiagramTree v) : s.DiagramTree (.equality (RForest.ofTrees ts))

/-- **A tree that a record holds**, up to its keys: its contour is that of trees of the record, or of the tree of a
box of a closed tree among its expressions. -/
def Record.HoldsContour (u : Record) (t : RTree) : Prop :=
  (∃ us : List RTree, (∀ v ∈ us, v ∈ u.rtrees) ∧ t.contourPairs = us.flatMap RTree.contourPairs) ∨
    ∃ t₀ w, ENode.detached t₀ w ∈ u.exprs ∧ t.contourPairs = t₀.contourPairs

/-- **Nodes consecutive in a round of an intermediate diagram of the operations on a tree, on the way from `s` to
`u`**: operations of Table 20 lead from a tree of the diagram at `s` through a tree `t'` to a tree that `u` holds
(the same items and corners, the keys apart), and the nodes are an interval of a run of the contour of `t'` between
two corner leaves (the items of a tree between two corners stand, in contour order, in one sector or stretch of one
face), or its dual. -/
def Record.TreeConsecutive (ws : WordProgram) (N : ℕ) (s u : Record) (L : List (ℕ × Bool)) : Prop :=
  ∃ t, s.DiagramTree t ∧ ∃ t' t'', Relation.ReflTransGen (RTree.TableStep ws N) t t' ∧
    Relation.ReflTransGen (RTree.TableStep ws N) t' t'' ∧ u.HoldsContour t'' ∧
    ∃ g ∈ contourRuns t'.contourPairs, L <:+: g ∨ wlpDualPairs L <:+: g

/-- **Nodes consecutive in the interval of a round that a rotation carries past the content**: the items at the first
`k` letters of the legs of a rotated content, as nodes with their orientation, or their dual. -/
def Record.RotConsecutive (K : RecordKit) (s : Record) (L : List (ℕ × Bool)) : Prop :=
  ∃ a k, ENode.rotate a k ∈ s.exprs ∧ ∃ x c, s.exprLegs K a = some x ∧ splitItems s.program k x.2 = some c ∧
    (L.map (fun y => Item.node y.1 y.2) <:+: c.1 ∨ (wlpDualPairs L).map (fun y => Item.node y.1 y.2) <:+: c.1)

/-- **A node gives an item** of a reading of the record. -/
def Record.GivesItem (s : Record) (q : ℕ) : Prop := ∃ f ∈ s.faces, ∃ it ∈ Record.faceReading f, it.node = q

/-- **The node at `q` of `ws`, written from `N`, is written for items consecutive in a round** of a record of `Ls`
(its faces, a rotation of its content, or an intermediate diagram of the operations on its trees on the way to a later
record of `Ls`), or it is a dual giving an item of a record of `Ls`. -/
def NodeWrittenFor (K : RecordKit) (Ls : List Record) (ws : WordProgram) (N q : ℕ) : Prop :=
  (∃ L, WUnfolds ws N q L ∧ ((∃ s ∈ Ls, s.ItemsConsecutive L ∨ s.RotConsecutive K L) ∨
      ∃ s u, [s, u].Sublist Ls ∧ s.TreeConsecutive ws N u L)) ∨
    ((∃ a, ws.getD q .empty = .dual a) ∧ ∃ s ∈ Ls, s.GivesItem q)

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **Every node written from `r` to `r'` is written for consecutive items** (Lemma 14.39 (b)): the program of `r'`
is written after that of `r`, and for records `ss` of the diagram between them (each reached from `r` by a row of
steps of the wiring record, with its program written before that of `r'`), every concatenation and every dual written from `r` to `r'` reads, through its children, nodes consecutive in a round of `r`, of one of `ss`, or of
`r'`. -/
def Record.NodesConsecutive (r r' : Record) : Prop :=
  r.program <+: r'.program ∧ ∃ ss : List Record,
    (∀ s ∈ ss, PlusRunInvW Cat K s ∧ Record.RunRow Cat K r s ∧ s.program <+: r'.program) ∧
    ∀ q, r.program.length ≤ q → q < r'.program.length → IsCatOrDual r'.program q →
      NodeWrittenFor K (r :: (ss ++ [r'])) r'.program r.program.length q

/-! ## Reading in a longer program, from an earlier bound -/

theorem getD_of_prefix_ne {ws ws' : WordProgram} (hp : ws <+: ws') {q : ℕ}
    (h : ws.getD q .empty ≠ .empty) : ws'.getD q .empty = ws.getD q .empty := by
  obtain ⟨m, rfl⟩ := hp
  have hq : q < ws.length := by
    by_contra hn; exact h (List.getD_eq_default _ _ (by omega))
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hq]

theorem WReads.of_prefix {ws ws' : WordProgram} (hp : ws <+: ws') {N q : ℕ} {L : List (ℕ × Bool)}
    (h : WReads ws N q L) : WReads ws' N q L := by
  induction h with
  | atom q => exact .atom q
  | cat hq h _ _ iha ihb => exact .cat hq ((getD_of_prefix_ne hp (by rw [h]; simp)).trans h) iha ihb
  | dual hq h _ iha => exact .dual hq ((getD_of_prefix_ne hp (by rw [h]; simp)).trans h) iha

theorem WReads.of_le {ws : WordProgram} {N N' q : ℕ} {L : List (ℕ × Bool)} (hN : N' ≤ N)
    (h : WReads ws N q L) : WReads ws N' q L := by
  induction h with
  | atom q => exact .atom q
  | cat hq h _ _ iha ihb => exact .cat (by omega) h iha ihb
  | dual hq h _ iha => exact .dual (by omega) h iha

theorem WUnfolds.of_prefix {ws ws' : WordProgram} (hp : ws <+: ws') {N q : ℕ} {L : List (ℕ × Bool)}
    (h : WUnfolds ws N q L) : WUnfolds ws' N q L := by
  rcases h with ⟨a, b, La, Lb, hq, ha, hb, rfl⟩ | ⟨a, La, hq, ha, rfl⟩
  · exact .inl ⟨a, b, La, Lb, (getD_of_prefix_ne hp (by rw [hq]; simp)).trans hq, ha.of_prefix hp,
      hb.of_prefix hp, rfl⟩
  · exact .inr ⟨a, La, (getD_of_prefix_ne hp (by rw [hq]; simp)).trans hq, ha.of_prefix hp, rfl⟩

theorem WUnfolds.of_le {ws : WordProgram} {N N' q : ℕ} {L : List (ℕ × Bool)} (hN : N' ≤ N)
    (h : WUnfolds ws N q L) : WUnfolds ws N' q L := by
  rcases h with ⟨a, b, La, Lb, hq, ha, hb, rfl⟩ | ⟨a, La, hq, ha, rfl⟩
  · exact .inl ⟨a, b, La, Lb, hq, ha.of_le hN, hb.of_le hN, rfl⟩
  · exact .inr ⟨a, La, hq, ha.of_le hN, rfl⟩

theorem IsCatOrDual.of_prefix {ws ws' : WordProgram} (hp : ws <+: ws') {q : ℕ} (hq : q < ws.length)
    (h : IsCatOrDual ws' q) : IsCatOrDual ws q := by
  obtain ⟨m, rfl⟩ := hp
  have e : (ws ++ m).getD q .empty = ws.getD q .empty := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hq]
  unfold IsCatOrDual at h ⊢; rw [e] at h; exact h

theorem RTree.TableStep.of_prefix {ws ws' : WordProgram} (hp : ws <+: ws') {N : ℕ} {t t' : RTree}
    (h : RTree.TableStep ws N t t') : RTree.TableStep ws' N t t' := by
  induction h with
  | reroot b k t H => exact .reroot b k t H
  | moveDown k p inv ts ks hk => exact .moveDown k p inv ts ks hk
  | merge k₁ p₁ k₂ p₂ k P inv₁ inv₂ c hP => exact .merge k₁ p₁ k₂ p₂ k P inv₁ inv₂ c (hP.of_prefix hp)
  | absorb k p inv kr k' z d kn Z hZ => exact .absorb k p inv kr k' z d kn Z (hZ.of_prefix hp)
  | dualize k p k' n c hn => exact .dualize k p k' n c (hn.of_prefix hp)
  | nest l₁ l₂ k p inv c => exact .nest l₁ l₂ k p inv c
  | under k p inv _ ih => exact .under k p inv ih
  | leg l₁ l₂ _ ih => exact .leg l₁ l₂ ih
  | mergeInv k₁ p₁ k₂ p₂ k P c hP => exact .mergeInv k₁ p₁ k₂ p₂ k P c (hP.of_prefix hp)
  | collapse t => exact .collapse t
  | splice l₁ m l₂ => exact .splice l₁ m l₂

theorem RTree.TableStep.of_le {ws : WordProgram} {N N' : ℕ} (hN : N' ≤ N) {t t' : RTree}
    (h : RTree.TableStep ws N t t') : RTree.TableStep ws N' t t' := by
  induction h with
  | reroot b k t H => exact .reroot b k t H
  | moveDown k p inv ts ks hk => exact .moveDown k p inv ts ks hk
  | merge k₁ p₁ k₂ p₂ k P inv₁ inv₂ c hP => exact .merge k₁ p₁ k₂ p₂ k P inv₁ inv₂ c (hP.of_le hN)
  | absorb k p inv kr k' z d kn Z hZ => exact .absorb k p inv kr k' z d kn Z (hZ.of_le hN)
  | dualize k p k' n c hn => exact .dualize k p k' n c (hn.of_le hN)
  | nest l₁ l₂ k p inv c => exact .nest l₁ l₂ k p inv c
  | under k p inv _ ih => exact .under k p inv ih
  | leg l₁ l₂ _ ih => exact .leg l₁ l₂ ih
  | mergeInv k₁ p₁ k₂ p₂ k P c hP => exact .mergeInv k₁ p₁ k₂ p₂ k P c (hP.of_le hN)
  | collapse t => exact .collapse t
  | splice l₁ m l₂ => exact .splice l₁ m l₂

theorem Record.TreeConsecutive.mono {ws ws' : WordProgram} {N N' : ℕ} (hp : ws <+: ws') (hN : N' ≤ N)
    {s u : Record} {L : List (ℕ × Bool)} (h : s.TreeConsecutive ws N u L) : s.TreeConsecutive ws' N' u L := by
  obtain ⟨t, ht, t', t'', h₁, h₂, hu, hg⟩ := h
  have hm : ∀ a b, RTree.TableStep ws N a b → RTree.TableStep ws' N' a b := fun a b h =>
    (h.of_prefix hp).of_le hN
  have hR : ∀ {a b}, Relation.ReflTransGen (RTree.TableStep ws N) a b →
      Relation.ReflTransGen (RTree.TableStep ws' N') a b := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (hm _ _ hbc)
  exact ⟨t, ht, t', t'', hR h₁, hR h₂, hu, hg⟩

/-- **Written for consecutive items, in a longer program, from an earlier bound, among more records.** -/
theorem NodeWrittenFor.mono {K : RecordKit} {Ls Ls' : List Record} {ws ws' : WordProgram} {N N' q : ℕ}
    (hL : Ls.Sublist Ls') (hp : ws <+: ws') (hN : N' ≤ N)
    (h : NodeWrittenFor K Ls ws N q) : NodeWrittenFor K Ls' ws' N' q := by
  rcases h with ⟨L, hU, (⟨s, hs, hc⟩ | ⟨s, u, hsu, hc⟩)⟩ | ⟨⟨a, ha⟩, s, hs, hg⟩
  · exact .inl ⟨L, (hU.of_prefix hp).of_le hN, .inl ⟨s, hL.subset hs, hc⟩⟩
  · exact .inl ⟨L, (hU.of_prefix hp).of_le hN, .inr ⟨s, u, hsu.trans hL, hc.mono hp hN⟩⟩
  · refine .inr ⟨⟨a, ?_⟩, s, hL.subset hs, hg⟩
    rw [getD_of_prefix_ne hp (by rw [ha]; simp)]; exact ha

/-! ## Composing, and the case of no node written -/

variable {Cat K}

/-- **Nodes written for consecutive items compose** across a record of the diagram reached from the first by a row of
steps. -/
theorem Record.NodesConsecutive.trans {r s r' : Record} (h₁ : Record.NodesConsecutive Cat K r s)
    (h₂ : Record.NodesConsecutive Cat K s r') (hs : PlusRunInvW Cat K s) (hr₁ : Record.RunRow Cat K r s) :
    Record.NodesConsecutive Cat K r r' := by
  obtain ⟨hp₁, ss₁, hI₁, hq₁⟩ := h₁
  obtain ⟨hp₂, ss₂, hI₂, hq₂⟩ := h₂
  have hle := hp₁.length_le
  refine ⟨hp₁.trans hp₂, ss₁ ++ s :: ss₂, ?_, fun q hq hq' hcd => ?_⟩
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨h1, h2, h3⟩ := hI₁ t ht
      exact ⟨h1, h2, h3.trans hp₂⟩
    · rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨hs, hr₁, hp₂⟩
      · obtain ⟨h1, h2, h3⟩ := hI₂ t ht
        exact ⟨h1, hr₁.trans h2, h3⟩
  · have hpre : (r :: (ss₁ ++ [s])).Sublist (r :: (ss₁ ++ s :: ss₂ ++ [r'])) :=
      (show (r :: (ss₁ ++ [s])) <+: (r :: (ss₁ ++ s :: ss₂ ++ [r'])) from ⟨ss₂ ++ [r'], by simp⟩).sublist
    have hsuf : (s :: (ss₂ ++ [r'])).Sublist (r :: (ss₁ ++ s :: ss₂ ++ [r'])) :=
      (show (s :: (ss₂ ++ [r'])) <:+ (r :: (ss₁ ++ s :: ss₂ ++ [r'])) from ⟨r :: ss₁, by simp⟩).sublist
    by_cases hlt : q < s.program.length
    · exact (hq₁ q hq hlt (hcd.of_prefix hp₂ hlt)).mono hpre hp₂ le_rfl
    · exact (hq₂ q (by omega) hq' hcd).mono hsuf (List.prefix_refl _) hle

/-- **No node written**: the program of `r'` is that of `r`, written after it. -/
theorem Record.NodesConsecutive.of_length {r r' : Record} (hp : r.program <+: r'.program)
    (hl : r'.program.length ≤ r.program.length) : Record.NodesConsecutive Cat K r r' :=
  ⟨hp, [], by simp, fun q hq hq' _ => absurd hq' (by omega)⟩

/-- **The same program.** -/
theorem Record.NodesConsecutive.of_program_eq {r r' : Record} (h : r'.program = r.program) :
    Record.NodesConsecutive Cat K r r' :=
  .of_length (h ▸ List.prefix_refl _) (by rw [h])

/-! ## The moves and the run -/

section Specs

variable (Cat K) {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A move writes every node for consecutive items** (Lemma 14.39 (b)): at a record of the run keeping the
invariant of the expansion, the cover of its faces, split readout leaves with their node shape, the shape of its
expressions for their targets and the sides of its rotations, where the configuration of the move applies, every
concatenation and every dual that the move writes reads nodes consecutive in a round. -/
def MoveSpecNodes (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    PlusInv Cat K r ∧ FaceCover Cat K r ∧ r.ReadoutsSplit ∧ r.ReadoutsNodeShape → ExprsTgtShape r.exprs →
      r.RotSides → ∀ r', op r d = some r' → Record.NodesConsecutive Cat K r r'

variable {Cat K D Kt letters decs PM}

/-- **The guarded move writes every node for consecutive items** where the move is. -/
theorem moveSpecNodes_shapedOp {kind : MoveKind} {op : Record → ℕ → Option Record}
    (h : MoveSpecNodes Cat K D Kt letters decs PM kind op) :
    MoveSpecNodes Cat K D Kt letters decs PM kind (shapedOp op) := by
  intro x r d hH hA hp hT hR r' hop
  rw [hH.shapedOp op d] at hop
  exact h x r d hH hA hp hT hR r' hop

/-- **The records written by the moves write every node for consecutive items.** -/
theorem runMoves_nodes {select : Record → Option (ℕ × ℕ)} {ops : MoveKind → Record → ℕ → Option Record}
    (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlusCoverN Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind))
    (hc : MovesClose D K Kt letters decs PM ops) (hr : ∀ kind, MoveSpecRotSides D K Kt letters decs PM kind (ops kind))
    (hnd : ∀ kind, MoveSpecNodes Cat K D Kt letters decs PM kind (ops kind)) (x : Input D) :
    ∀ (f k : ℕ) (r : Record), RunStateCoverN D K Kt letters decs PM Cat x k r →
      List.IsChain (Record.NodesConsecutive Cat K) (r :: (runMoves select ops f r).1) := by
  intro f
  induction f with
  | zero => intro k r _; simp [runMoves]
  | succ f ih =>
      intro k r hs
      rcases hselr : select r with _ | ⟨c, d⟩
      · simp [runMoves, hselr]
      · obtain ⟨kind, hcode, ha⟩ := hsel.1 r c d hselr
        have hkind : MoveKind.ofCode c = kind := by rw [← hcode, MoveKind.ofCode_code]
        rcases hop : ops kind r d with _ | r'
        · simp [runMoves, hselr, hkind, hop]
        · have hs' := hs.step (hm kind) (hmp kind) (hd kind) hc (hr kind) ha hop
          have hrow := hnd kind x r d hs.1.1 ha ⟨hs.1.2.2.2.2.2.2.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
            hs.1.2.2.2.2.2.2.2 hs.2.2.2.2 r' hop
          simp only [runMoves, hselr, hkind, hop]
          exact List.IsChain.cons_cons hrow (ih (k + 1) r' hs')

end Specs

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (S : Section14Pieces D)

/-- **Consecutive records of the run of Lemma 14.23 write every node for consecutive items**, when every move does. -/
theorem records_nodes (hnd : ∀ kind, MoveSpecNodes S.cat S.K D S.Kt S.letters S.decs S.PM kind (S.ops kind))
    (x : Input D) : List.IsChain (Record.NodesConsecutive S.cat S.K) (S.run x).records :=
  runMoves_nodes (selectMove_spec D S.K S.Kt S.letters S.decs S.PM) S.moves S.movesPlus S.movesTgtShape S.close
    S.movesRotSides hnd x (edges D x / 2) 0 (S.entrance x) (S.runState_entrance x)

end Section14Pieces

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **At the matrix of the datum, consecutive records of the run write every node for consecutive items**, when each
of the five moves does. -/
theorem Section14Concrete.records_nodes (S : Section14Concrete X Cp)
    (hnd : ∀ kind, MoveSpecNodes (concreteCat X) (recordKit X Cp.tagPeriod) D (concreteKt X) (routeBlocks X).letters
      (routeBlocks X).decs (concretePM X) kind (S.op kind)) (x : Input D) :
    List.IsChain (Record.NodesConsecutive (concreteCat X) (recordKit X Cp.tagPeriod)) (S.pieces.run x).records :=
  S.pieces.records_nodes (fun kind => moveSpecNodes_shapedOp (hnd kind)) x

end Route

end SymPlGH.Paper.Section14Record
