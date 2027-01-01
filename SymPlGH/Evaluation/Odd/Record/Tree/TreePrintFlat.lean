module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVPrime

/-!
# The flat preorder of a distributed tree

Lemma 15.24 (the two trees are printed in polynomial time),
Lemma 15.24 (the tree format: node types in preorder).

A distributed tree with the types of its leaf positions is printed as its preorder with each leaf
carrying its type (`flatOf`). The physical tree of the format is this word read node by node
(`preorder_physOf`). The operations of the tree states become operations on words: substituting a
tree at the leaf `p` replaces the `p`-th leaf token by the flat word of that tree (`flatOf_subst`),
and twisting the first leaves wraps each of them in a twist node (`flatOf_twistFrom`).

* `flatOf`, `nLeaves`, `replLeaf`, `twistFT`.
* `preorder_physOf`, `flatOf_star`, `flatOf_subst`, `flatOf_twistFrom`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Odd.Phase (PTree)

namespace DTree

variable {ν α : Type}

mutual
/-- **The flat preorder** of a tree: each node, and each leaf with its type, the types taken in
order. -/
def flatOf : DTree ν → List (Option α) → List (Option α ⊕ ν)
  | leaf, ts => [Sum.inl (ts.headD none)]
  | node k cs, ts => Sum.inr k :: flatOfL cs ts
/-- The flat preorder of a list of trees. -/
def flatOfL : List (DTree ν) → List (Option α) → List (Option α ⊕ ν)
  | [], _ => []
  | c :: cs, ts => flatOf c (ts.take c.leaves) ++ flatOfL cs (ts.drop c.leaves)
end

/-- The number of leaf tokens of a flat word. -/
def nLeaves {β γ : Type} (l : List (β ⊕ γ)) : ℕ := l.countP Sum.isLeft

/-- **Replace the leaf token `p`** of a flat word by a word. -/
def replLeaf {β γ : Type} (p : ℕ) (S : List (β ⊕ γ)) : List (β ⊕ γ) → List (β ⊕ γ)
  | [] => []
  | Sum.inl b :: l => if p = 0 then S ++ l else Sum.inl b :: replLeaf (p - 1) S l
  | Sum.inr k :: l => Sum.inr k :: replLeaf p S l

/-- The empty list has no leaves. -/
theorem nLeaves_nil {β γ : Type} : nLeaves ([] : List (β ⊕ γ)) = 0 := rfl

/-- A left entry adds a leaf. -/
theorem nLeaves_cons_inl {β γ : Type} (b : β) (l : List (β ⊕ γ)) :
    nLeaves (Sum.inl b :: l) = nLeaves l + 1 := by
  simp [nLeaves, List.countP_cons]

/-- A right entry adds no leaf. -/
theorem nLeaves_cons_inr {β γ : Type} (k : γ) (l : List (β ⊕ γ)) :
    nLeaves (Sum.inr k :: l) = nLeaves l := by
  simp [nLeaves]

/-- The leaves of a concatenation are the sum. -/
theorem nLeaves_append {β γ : Type} (A B : List (β ⊕ γ)) :
    nLeaves (A ++ B) = nLeaves A + nLeaves B := by
  simp [nLeaves, List.countP_append]

/-- Replacing a leaf of a concatenation replaces it in the part that holds it. -/
theorem replLeaf_append {β γ : Type} (S : List (β ⊕ γ)) :
    ∀ (A B : List (β ⊕ γ)) (p : ℕ), replLeaf p S (A ++ B) =
      if p < nLeaves A then replLeaf p S A ++ B else A ++ replLeaf (p - nLeaves A) S B
  | [], B, p => by simp [nLeaves_nil]
  | Sum.inl b :: A, B, p => by
    rw [List.cons_append, replLeaf, replLeaf, nLeaves_cons_inl]
    by_cases hp : p = 0
    · subst hp
      simp
    · rw [replLeaf_append S A B (p - 1)]
      simp only [hp, ite_false]
      by_cases h : p - 1 < nLeaves A
      · simp [h, show p < nLeaves A + 1 by omega]
      · simp only [h, ite_false, show ¬ p < nLeaves A + 1 by omega, List.cons_append]
        congr 2
        congr 1
        omega
  | Sum.inr k :: A, B, p => by
    rw [List.cons_append, replLeaf, replLeaf, nLeaves_cons_inr, replLeaf_append S A B p]
    split_ifs <;> simp

/-- Replacing a leaf past the leaves of the list leaves it unchanged. -/
theorem replLeaf_of_le {β γ : Type} (S : List (β ⊕ γ)) :
    ∀ (A : List (β ⊕ γ)) (p : ℕ), nLeaves A ≤ p → replLeaf p S A = A
  | [], _, _ => rfl
  | Sum.inl b :: A, p, h => by
    rw [nLeaves_cons_inl] at h
    rw [replLeaf, ite_eq_right (show p ≠ 0 by omega), replLeaf_of_le S A (p - 1) (by omega)]
  | Sum.inr k :: A, p, h => by
    rw [nLeaves_cons_inr] at h
    rw [replLeaf, replLeaf_of_le S A p h]

mutual
/-- The flat tokens of a tree have its number of leaves. -/
theorem nLeaves_flatOf : ∀ (T : DTree ν) (ts : List (Option α)), nLeaves (flatOf T ts) = T.leaves
  | leaf, ts => by simp [flatOf, nLeaves, leaves]
  | node k cs, ts => by
    rw [flatOf, nLeaves_cons_inr, nLeaves_flatOfL cs ts, leaves]
/-- The flat tokens of a tree list have its number of leaves. -/
theorem nLeaves_flatOfL : ∀ (cs : List (DTree ν)) (ts : List (Option α)),
    nLeaves (flatOfL cs ts) = leavesL cs
  | [], ts => rfl
  | c :: cs, ts => by
    rw [flatOfL, nLeaves_append, nLeaves_flatOf c, nLeaves_flatOfL cs, leavesL]
end

/-- The flat tokens of a list of leaves are the slots. -/
theorem flatOfL_replicate : ∀ (m : ℕ) (N : List (Option α)), N.length = m →
    flatOfL (List.replicate m (leaf : DTree ν)) N = N.map Sum.inl
  | 0, N, h => by
    rw [List.length_eq_zero_iff] at h
    subst h
    rfl
  | m + 1, N, h => by
    cases N with
    | nil => simp at h
    | cons t N =>
      rw [List.replicate_succ, flatOfL, flatOfL_replicate m (List.drop (leaf : DTree ν).leaves (t :: N))
        (by simp [leaves]; simpa using h)]
      simp [flatOf, leaves]

/-- For `p < c ≤ |ts|`, after replacing slot `p` by `N`, the first `c - 1 + |N|` entries are the
    first `c` entries with slot `p` replaced by `N`. -/
theorem take_repl {β : Type} (N : List β) : ∀ (ts : List β) (p c : ℕ), p < c → c ≤ ts.length →
    (ts.take p ++ N ++ ts.drop (p + 1)).take (c - 1 + N.length) =
      (ts.take c).take p ++ N ++ (ts.take c).drop (p + 1)
  | [], p, c, hp, hc => by simp at hc; omega
  | t :: ts, 0, c, hp, hc => by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp [List.take_append]
  | t :: ts, p + 1, c, hp, hc => by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have e : c' + 1 - 1 + N.length = (c' - 1 + N.length) + 1 := by omega
    rw [e]
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    rw [take_repl N ts p c' (by omega) (by simp at hc; omega)]

/-- The suffix after a replaced slot is the original suffix. -/
theorem drop_repl {β : Type} (N : List β) : ∀ (ts : List β) (p c : ℕ), p < c → c ≤ ts.length →
    (ts.take p ++ N ++ ts.drop (p + 1)).drop (c - 1 + N.length) = ts.drop c
  | [], p, c, hp, hc => by simp at hc; omega
  | t :: ts, 0, c, hp, hc => by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp [List.drop_append]
  | t :: ts, p + 1, c, hp, hc => by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have e : c' + 1 - 1 + N.length = (c' - 1 + N.length) + 1 := by omega
    rw [e]
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    rw [drop_repl N ts p c' (by omega) (by simp at hc; omega)]

/-- Replacing a slot past the prefix keeps the prefix. -/
theorem take_repl_le {β : Type} (N : List β) : ∀ (ts : List β) (p c : ℕ), c ≤ p → p < ts.length →
    (ts.take p ++ N ++ ts.drop (p + 1)).take c = ts.take c
  | [], p, c, _, h' => by simp at h'
  | t :: ts, p, 0, _, _ => by simp
  | t :: ts, p, c + 1, h, h' => by
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    rw [take_repl_le N ts p' c (by omega) (by simp at h'; omega)]

/-- Replacing a slot past the prefix replaces it in the suffix. -/
theorem drop_repl_le {β : Type} (N : List β) : ∀ (ts : List β) (p c : ℕ), c ≤ p → p < ts.length →
    (ts.take p ++ N ++ ts.drop (p + 1)).drop c =
      (ts.drop c).take (p - c) ++ N ++ (ts.drop c).drop (p - c + 1)
  | [], p, c, _, h => by simp at h
  | t :: ts, p, 0, _, _ => by simp
  | t :: ts, p, c + 1, h, h' => by
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    rw [drop_repl_le N ts p' c (by omega) (by simp at h'; omega)]
    congr 3 <;> omega

variable (S : DTree ν) (N : List (Option α))

mutual
/-- **Substitution at a leaf replaces its token.** -/
theorem flatOf_subst (hN : N.length = S.leaves) : ∀ (T : DTree ν) (ts : List (Option α)) (p : ℕ), p < T.leaves →
    ts.length = T.leaves →
    flatOf (subst p S T) (ts.take p ++ N ++ ts.drop (p + 1)) = replLeaf p (flatOf S N) (flatOf T ts)
  | leaf, ts, p, hp, hts => by
    have hp0 : p = 0 := by simpa [leaves] using hp
    subst hp0
    obtain ⟨t, rfl⟩ : ∃ t, ts = [t] := by
      rw [leaves] at hts
      exact List.length_eq_one_iff.mp hts
    simp [subst, flatOf, replLeaf]
  | node k cs, ts, p, hp, hts => by
    rw [subst, flatOf, flatOf, replLeaf]
    rw [leaves] at hp hts
    rw [flatOfL_substL hN cs ts p hp hts]
/-- The flat tokens after substituting a tree at a leaf are the flat tokens with the leaf replaced.
-/
theorem flatOfL_substL (hN : N.length = S.leaves) : ∀ (cs : List (DTree ν)) (ts : List (Option α)) (p : ℕ), p < leavesL cs →
    ts.length = leavesL cs →
    flatOfL (substL p S cs) (ts.take p ++ N ++ ts.drop (p + 1)) =
      replLeaf p (flatOf S N) (flatOfL cs ts)
  | [], _, _, hp, _ => by simp [leavesL] at hp
  | c :: cs, ts, p, hp, hts => by
    rw [leavesL] at hp hts
    rw [substL, flatOfL, replLeaf_append, nLeaves_flatOf]
    split_ifs with hpc
    · rw [flatOfL, leaves_subst p S c hpc, ← hN, take_repl N ts p c.leaves hpc (by omega),
        drop_repl N ts p c.leaves hpc (by omega),
        flatOf_subst hN c (ts.take c.leaves) p (by simpa using hpc) (by simp; omega)]
    · rw [flatOfL, take_repl_le N ts p c.leaves (by omega) (by omega),
        drop_repl_le N ts p c.leaves (by omega) (by omega),
        flatOfL_substL hN cs (ts.drop c.leaves) (p - c.leaves) (by omega) (by simp; omega)]
end

/-- The flat tokens of a node over leaves are the node followed by the slots. -/
theorem flatOf_node_replicate (k : ν) (N : List (Option α)) :
    flatOf (node k (List.replicate N.length (leaf : DTree ν))) N = Sum.inr k :: N.map Sum.inl := by
  rw [flatOf, flatOfL_replicate N.length N rfl]

/-- A list is its prefix, the entry at `n`, and its suffix. -/
theorem take_getD_drop {β : Type} (ts : List (Option β)) (n : ℕ) (hn : n < ts.length) :
    ts.take n ++ [ts.getD n none] ++ ts.drop (n + 1) = ts := by
  rw [List.append_assoc, List.singleton_append, List.getD_eq_getElem _ _ hn,
    List.cons_getElem_drop_succ, List.take_append_drop]

end DTree

open DTree

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The flat star of a node**: the node followed by its leaves with the given types. -/
theorem flatOf_star (k : DNode R) (N : List (Option (Fin R.letters)))
    (hN : N.length = (R.dOutputs k).length) :
    flatOf (DTree.star (R.distAlphabet laws) k) N = Sum.inr k :: N.map Sum.inl := by
  unfold DTree.star
  change flatOf (node k (List.replicate (R.dOutputs k).length leaf)) N = _
  rw [← hN, flatOf_node_replicate]

/-- **The twist of the first leaves of a flat word**: the leaf tokens `n, n + 1, …` are wrapped in
twist nodes with the types `os`. -/
def twistFT (h : R.Perms) (ts : List (Option (Fin R.letters))) :
    ℕ → List (Option (Fin R.letters)) → List (Option (Fin R.letters) ⊕ DNode R) →
      List (Option (Fin R.letters) ⊕ DNode R)
  | _, [], l => l
  | n, o :: os, l => twistFT h ts (n + 1) os (replLeaf n [Sum.inr (.twist o h), Sum.inl (ts.getD n none)] l)

/-- **Twisting the first leaves of a tree wraps their tokens.** -/
theorem flatOf_twistFrom (h : R.Perms) : ∀ (os : List (Option (Fin R.letters))) (n : ℕ)
    (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))), n + os.length ≤ T.leaves →
    ts.length = T.leaves → flatOf (R.twistFrom laws h n os T) ts = R.twistFT h ts n os (flatOf T ts)
  | [], _, _, _, _, _ => rfl
  | o :: os, n, T, ts, hn, hts => by
    simp only [List.length_cons] at hn
    have hS : (DTree.star (R.distAlphabet laws) (.twist o h)).leaves = 1 := by
      rw [DTree.leaves_star]; rfl
    have hlv : (DTree.subst n (DTree.star (R.distAlphabet laws) (.twist o h)) T).leaves = T.leaves := by
      rw [DTree.leaves_subst _ _ T (by omega), hS]; omega
    have key := flatOf_subst (DTree.star (R.distAlphabet laws) (.twist o h)) [ts.getD n none]
      (by rw [hS]; rfl) T ts n (by omega) hts
    rw [take_getD_drop ts n (by omega), R.flatOf_star laws _ _ rfl] at key
    change flatOf (R.twistFrom laws h (n + 1) os
      (DTree.subst n (DTree.star (R.distAlphabet laws) (.twist o h)) T)) ts = _
    rw [flatOf_twistFrom h os (n + 1) _ ts (by omega) (by omega), key]
    rfl

/-- The physical node of a flat token. -/
def physTok (s : Bool) : Option (Fin R.letters) ⊕ DNode R → PNode R :=
  Sum.elim (PNode.slot s) (PNode.inner s)

mutual
/-- **The preorder of the physical tree is the flat word read node by node.** -/
theorem preorder_physOf (s : Bool) : ∀ (T : DTree (DNode R)) (ts : List (Option (Fin R.letters))),
    (R.physOf s T ts).preorder = (flatOf T ts).map (R.physTok s)
  | .leaf, ts => rfl
  | .node k cs, ts => by
    change PNode.inner s k :: PTree.preorderL (R.physOfL s cs ts) = _
    rw [preorderL_physOfL s cs ts]
    rfl
/-- The preorder of physical trees is the physical tokens of their flat tokens. -/
theorem preorderL_physOfL (s : Bool) : ∀ (cs : List (DTree (DNode R)))
    (ts : List (Option (Fin R.letters))),
    PTree.preorderL (R.physOfL s cs ts) = (flatOfL cs ts).map (R.physTok s)
  | [], _ => rfl
  | c :: cs, ts => by
    change (R.physOf s c (ts.take c.leaves)).preorder ++
      PTree.preorderL (R.physOfL s cs (ts.drop c.leaves)) = _
    rw [preorder_physOf s c, preorderL_physOfL s cs, flatOfL, List.map_append]
end

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
