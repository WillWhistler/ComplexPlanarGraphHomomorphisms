module

public import SymPlGH.Paper.Section14RecordProgramOpsLoop

/-!
# Folds of the trees of a record, step by step (proof of Lemma 14.23)

A fold of a tree of a record (`RTree.foldWith`) computes a value at every node from the values of its subtrees,
threading a state from leaf to leaf in the order of the tokens: an equality tensor from the values of its further
legs, a crossing from the value of its child, a readout leaf and a corner leaf from their numbers. Its four rules
are machines (`FoldAlg`).

The fold is read on the tokens of the tree (`RTree.code`) by a machine with a stack (`tokStep`): a state is the
tokens left, the stack of open nodes (tag, numbers, legs still to come, values of the legs done), the value of the
node just finished, and the threaded state. A node takes at most three steps: its first token, its end, and the
delivery of its value to the node above (`foldStep_tree`), so `3 |code|` steps compute the fold
(`foldStep_iterate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- **The rules of a fold of the trees**, as machines: at an equality tensor from the values of its further legs, at
a crossing from its key, node, passage and the value of its child, at a readout leaf and at a corner leaf from their
numbers; each with the threaded state. `v₀` is a value read where none is given. -/
structure FoldAlg (V S : Type) (eV : BitEncoding V) (eS : BitEncoding S) where
  v₀ : V
  eqP : Program (List V × S) (V × S) (prodBitEncoding (listBitEncoding eV) eS) (prodBitEncoding eV eS)
  crossProgram : Program ((ℕ × ℕ × Bool) × V × S) (V × S)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB)) (prodBitEncoding eV eS)) (prodBitEncoding eV eS)
  readoutP : Program ((ℕ × ℕ × ℕ × ℕ) × S) (V × S)
    (prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) eS) (prodBitEncoding eV eS)
  cornerP : Program (ℕ × S) (V × S) (prodBitEncoding NB eS) (prodBitEncoding eV eS)

namespace FoldAlg

variable {V S : Type} {eV : BitEncoding V} {eS : BitEncoding S} (A : FoldAlg V S eV eS)

mutual
/-- **The fold of a tree.** -/
def tree : RTree → S → V × S
  | .equality cs, s => A.eqP.run (forest cs s)
  | .crossing key p inv c, s => A.crossProgram.run ((key, p, inv), tree c s)
  | .readout key k p d, s => A.readoutP.run ((key, k, p, d), s)
  | .corner c, s => A.cornerP.run (c, s)

/-- The folds of the further legs of an equality tensor, in order, threading the state. -/
def forest : RForest → S → List V × S
  | .nil, s => ([], s)
  | .cons t rest, s => ((tree t s).1 :: (forest rest (tree t s).2).1, (forest rest (tree t s).2).2)
end

/-! ## The machine -/

/-- An open node: its tag, its numbers, the legs still to come and the values of the legs done. -/
abbrev FoldFrame (V : Type) := ℕ × List ℕ × ℕ × List V

/-- A state of the machine: the tokens left, the open nodes, the value just finished and the threaded state. -/
abbrev FSt (V S : Type) := List ℕ × List (FoldFrame V) × Option V × S

/-- The open node that stands for none. -/
def frame₀ : FoldFrame V := (0, [], 1, [])

/-- **The end of an open node**: the rule of an equality tensor or of a crossing on the values of its legs. -/
def finish (f : FoldFrame V) (s : S) : V × S :=
  if f.1 = 0 then A.eqP.run (f.2.2.2, s)
  else A.crossProgram.run ((f.2.1.getD 0 0, f.2.1.getD 1 0, decide (f.2.1.getD 2 0 = 1)), f.2.2.2.headD A.v₀, s)

/-- **The first token of a node**: an equality tensor or a crossing opens a node; a leaf is finished at once. -/
def header (x : FSt V S) : FSt V S :=
  let r := x.1
  let tag := r.headD 4
  if tag = 0 then (r.drop 2, (0, [], r.getD 1 0, []) :: x.2.1, x.2.2.1, x.2.2.2)
  else if tag = 1 then (r.drop 4, (1, [r.getD 1 0, r.getD 2 0, r.getD 3 0], 1, []) :: x.2.1, x.2.2.1, x.2.2.2)
  else if tag = 2 then
    (r.drop 5, x.2.1, some (A.readoutP.run ((r.getD 1 0, r.getD 2 0, r.getD 3 0, r.getD 4 0), x.2.2.2)).1,
      (A.readoutP.run ((r.getD 1 0, r.getD 2 0, r.getD 3 0, r.getD 4 0), x.2.2.2)).2)
  else if tag = 3 then
    (r.drop 2, x.2.1, some (A.cornerP.run (r.getD 1 0, x.2.2.2)).1, (A.cornerP.run (r.getD 1 0, x.2.2.2)).2)
  else x

/-- **One step of the machine**: deliver the value just finished to the open node above; or end an open node whose
legs are all done; or read the first token of the next node. -/
def tokStep (x : FSt V S) : FSt V S :=
  if x.2.2.1.isSome then
    if x.2.1.isEmpty then x
    else
      let f := x.2.1.headD frame₀
      (x.1, (f.1, f.2.1, f.2.2.1 - 1, f.2.2.2 ++ [x.2.2.1.getD A.v₀]) :: x.2.1.tail, none, x.2.2.2)
  else if !x.2.1.isEmpty && decide ((x.2.1.headD frame₀).2.2.1 = 0) then
    (x.1, x.2.1.tail, some (A.finish (x.2.1.headD frame₀) x.2.2.2).1, (A.finish (x.2.1.headD frame₀) x.2.2.2).2)
  else A.header x

/-- The open nodes allow the first token of the next node: none is open, or the last one has legs to come. -/
def Ready (stk : List (FoldFrame V)) : Prop := stk = [] ∨ (stk.headD frame₀).2.2.1 ≠ 0

theorem foldStep_header {r : List ℕ} {stk : List (FoldFrame V)} {s : S} (h : Ready stk) :
    A.tokStep (r, stk, none, s) = A.header (r, stk, none, s) := by
  unfold tokStep
  simp only [Option.isSome_none, Bool.false_eq_true, if_false]
  rcases h with rfl | h
  · simp
  · have h' : (stk.head?.getD frame₀).2.2.1 ≠ 0 := by simpa [List.headD_eq_head?_getD] using h
    simp [h']

theorem iterate_add_eq {α : Type} (f : α → α) {a b c : α} {m n : ℕ} (h₁ : f^[m] a = b) (h₂ : f^[n] b = c) :
    f^[n + m] a = c := by
  rw [Function.iterate_add_apply, h₁, h₂]

mutual
/-- **A tree read by the machine**: from its tokens, at most `3 nodes - 1` steps give its fold. -/
theorem foldStep_tree : ∀ (t : RTree) (rest : List ℕ) (stk : List (FoldFrame V)) (s : S), Ready stk →
    ∃ k, k + 1 ≤ 3 * t.nodes ∧
      A.tokStep^[k] (t.code ++ rest, stk, none, s) = (rest, stk, some (A.tree t s).1, (A.tree t s).2)
  | .equality cs, rest, stk, s, h => by
      have h₁ : A.tokStep (RTree.code (.equality cs) ++ rest, stk, none, s) =
          (cs.code ++ rest, (0, [], cs.length + 0, []) :: stk, none, s) := by
        rw [foldStep_header A h]; simp [header, RTree.code]
      obtain ⟨k, hk, h₂⟩ := foldStep_forest cs rest 0 [] [] stk s 0
      have h₃ : A.tokStep (rest, (0, [], 0, [] ++ (A.forest cs s).1) :: stk, none, (A.forest cs s).2) =
          (rest, stk, some (A.tree (.equality cs) s).1, (A.tree (.equality cs) s).2) := by
        simp [tokStep, finish, tree]
      refine ⟨1 + (k + 1), by simp only [RTree.nodes]; omega, ?_⟩
      exact iterate_add_eq _ (iterate_add_eq _ (by simpa using h₁) h₂) (by simpa using h₃)
  | .crossing key p inv c, rest, stk, s, h => by
      have h₁ : A.tokStep (RTree.code (.crossing key p inv c) ++ rest, stk, none, s) =
          (c.code ++ rest, (1, [key, p, inv.toNat], 1, []) :: stk, none, s) := by
        rw [foldStep_header A h]; simp [header, RTree.code]
      obtain ⟨k, hk, h₂⟩ := foldStep_tree c rest ((1, [key, p, inv.toNat], 1, []) :: stk) s (Or.inr (by simp))
      have h₃ : A.tokStep (rest, (1, [key, p, inv.toNat], 1, []) :: stk, some (A.tree c s).1, (A.tree c s).2) =
          (rest, (1, [key, p, inv.toNat], 0, [(A.tree c s).1]) :: stk, none, (A.tree c s).2) := by
        simp [tokStep]
      have h₄ : A.tokStep (rest, (1, [key, p, inv.toNat], 0, [(A.tree c s).1]) :: stk, none, (A.tree c s).2) =
          (rest, stk, some (A.tree (.crossing key p inv c) s).1, (A.tree (.crossing key p inv c) s).2) := by
        have hinv : decide (inv.toNat = 1) = inv := by cases inv <;> rfl
        simp [tokStep, finish, tree, hinv]
      refine ⟨1 + (1 + (k + 1)), by simp only [RTree.nodes]; omega, ?_⟩
      exact iterate_add_eq _ (iterate_add_eq _ (iterate_add_eq _ (by simpa using h₁) h₂) (by simpa using h₃))
        (by simpa using h₄)
  | .readout key k' p d, rest, stk, s, h => by
      refine ⟨1, by simp [RTree.nodes], ?_⟩
      simp only [Function.iterate_one]
      rw [foldStep_header A h]
      simp [header, RTree.code, tree]
  | .corner c, rest, stk, s, h => by
      refine ⟨1, by simp [RTree.nodes], ?_⟩
      simp only [Function.iterate_one]
      rw [foldStep_header A h]
      simp [header, RTree.code, tree]

/-- **The further legs of an open node read by the machine**: at most `3 nodes` steps give their folds, delivered to
the open node. -/
theorem foldStep_forest : ∀ (cs : RForest) (rest : List ℕ) (m : ℕ) (fl : List ℕ) (done : List V)
    (stk : List (FoldFrame V)) (s : S) (tag : ℕ),
    ∃ k, k ≤ 3 * cs.nodes ∧
      A.tokStep^[k] (cs.code ++ rest, (tag, fl, cs.length + m, done) :: stk, none, s) =
        (rest, (tag, fl, m, done ++ (A.forest cs s).1) :: stk, none, (A.forest cs s).2)
  | .nil, rest, m, fl, done, stk, s, tag => ⟨0, Nat.zero_le _, by simp [RForest.code, RForest.length, forest]⟩
  | .cons t cs, rest, m, fl, done, stk, s, tag => by
      obtain ⟨k₁, hk₁, h₁⟩ := foldStep_tree t (cs.code ++ rest) ((tag, fl, cs.length + 1 + m, done) :: stk) s
        (Or.inr (by simp))
      have h₂ : A.tokStep (cs.code ++ rest, (tag, fl, cs.length + 1 + m, done) :: stk, some (A.tree t s).1,
          (A.tree t s).2) = (cs.code ++ rest, (tag, fl, cs.length + m, done ++ [(A.tree t s).1]) :: stk, none,
          (A.tree t s).2) := by
        simp [tokStep]
      obtain ⟨k₃, hk₃, h₃⟩ := foldStep_forest cs rest m fl (done ++ [(A.tree t s).1]) stk (A.tree t s).2 tag
      refine ⟨k₃ + (1 + k₁), by simp only [RForest.nodes]; omega, ?_⟩
      have e : (RForest.cons t cs).code ++ rest = t.code ++ (cs.code ++ rest) := by
        simp [RForest.code]
      have e' : (RForest.cons t cs).length + m = cs.length + 1 + m := by simp [RForest.length]
      rw [e, e']
      refine iterate_add_eq _ (iterate_add_eq _ h₁ (by simpa using h₂)) ?_
      rw [h₃]
      simp [forest]
end

/-- The final state of the machine stays. -/
theorem foldStep_final (v : V) (s : S) : A.tokStep ([], [], some v, s) = ([], [], some v, s) := by
  simp [tokStep]

mutual
theorem RTree.nodes_le_code : ∀ t : RTree, t.nodes ≤ t.code.length
  | .equality cs => by have := RForest.nodes_le_code cs; simp [RTree.nodes, RTree.code]; omega
  | .crossing _ _ _ c => by have := RTree.nodes_le_code c; simp [RTree.nodes, RTree.code]; omega
  | .readout _ _ _ _ => by simp [RTree.nodes, RTree.code]
  | .corner _ => by simp [RTree.nodes, RTree.code]

theorem RForest.nodes_le_code : ∀ cs : RForest, cs.nodes ≤ cs.code.length
  | .nil => by simp [RForest.nodes, RForest.code]
  | .cons t rest => by
      have := RTree.nodes_le_code t
      have := RForest.nodes_le_code rest
      simp [RForest.nodes, RForest.code]; omega
end

/-- **The machine computes the fold** after any number of steps from `3 nodes` on. -/
theorem foldStep_iterate (t : RTree) (s : S) (n : ℕ) (hn : 3 * t.nodes ≤ n) :
    A.tokStep^[n] (t.code, [], none, s) = ([], [], some (A.tree t s).1, (A.tree t s).2) := by
  obtain ⟨k, hk, h⟩ := foldStep_tree A t [] [] s (Or.inl rfl)
  rw [List.append_nil] at h
  obtain ⟨j, rfl⟩ : ∃ j, n = j + k := ⟨n - k, by omega⟩
  rw [Function.iterate_add_apply, h]
  clear hn h hk
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, foldStep_final, ih]

end FoldAlg

end SymPlGH.Paper.Section14Record
