module

public import SymPlGH.Evaluation.Odd.Record.JoinStepCorrect
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Encoding.ListSizeMonotone

/-!
# The tables of the tree of intervals by a capped fold

Section 15 (at a leaf the matrix for each pair of boundary indices is stored; at a join the
two child matrices are tensored and the common indices contracted), Theorem 15.20 (local contractions forming
a table from saved tables are sums of polynomially many products of bounded length at binary nodes, so the
determinant bound is never iterated as a height recurrence down the tree).

The tree of intervals is traversed in postorder. A leaf pushes its tables; a join pops the tables of its two
children and pushes the tables of the node (`joinStep`: the candidate tables by its scheme, then the join core).
The fold is `cappedThreadFold` with a unary cap: when the tables of every node have encoded size at most `B`,
every state of the fold has size at most `2 (N (B + 1) + 1)` for a tree with `N` nodes
(`stateAfter_size_le`), and the capped fold returns the tables of the root (`treeFold_run`).

* `JTree`: a tree of intervals with its leaf tables and, at every join, its scheme, test keys and Gram key.
* `JTree.entries`, `JTree.eval`, `JTree.evals`, `JTree.size`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.JoinProg

open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped BigOperators

/-- An entry of the postorder traversal: a leaf flag with the leaf tables, and the scheme, the test keys and the
Gram key of a join. -/
abbrev JEntry (K : Type) := (Bool × Tab K) × (List (List Term) × (List ℕ × ℕ))

/-- **A tree of intervals** with its leaf tables and the data of its joins. -/
inductive JTree (K : Type) where
  | leaf (T : Tab K) : JTree K
  | node (sch : List (List Term)) (tests : List ℕ) (gram : ℕ) (l r : JTree K) : JTree K

namespace JTree

variable {K : Type}

/-- The postorder entries. -/
def entries : JTree K → List (JEntry K)
  | leaf T => [((true, T), ([], ([], 0)))]
  | node sch tests gram l r => l.entries ++ r.entries ++ [((false, []), (sch, (tests, gram)))]

/-- The number of nodes. -/
def size : JTree K → ℕ
  | leaf _ => 1
  | node _ _ _ l r => l.size + r.size + 1

end JTree

variable {d : ℕ} (P : Presentation d) (conj : P.K →+* P.K) (c : ℕ)

local notation "KB" => P.bitEncoding
local notation "K4" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding)))
local notation "K5" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))))
local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TL" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding
  (prodBitEncoding natBitEncoding natBitEncoding)))

/-- The encoding of an entry. -/
abbrev jEntryBits : BitEncoding (JEntry P.K) :=
  prodBitEncoding (prodBitEncoding boolBitEncoding K5) (prodBitEncoding (listBitEncoding TL) (prodBitEncoding NL NB))

/-- The encoding of the state: the stack of tables. -/
abbrev stackBits : BitEncoding (List (Tab P.K)) := listBitEncoding K5

/-- **The tables of a join** from the tables of its two children. -/
def joinTables (sch : List (List Term)) (tests : List ℕ) (gram : ℕ) (T₁ T₂ : Tab P.K) : Tab P.K :=
  (coreProgram P conj c).run ((candProgram P c).run (sch, T₁, T₂), (tests, gram))
/-- **One step of the fold**: a leaf pushes its tables, a join replaces the two top tables `T₂ :: T₁ :: _` by
the tables of the node. -/
def joinStep : Program (List (Tab P.K) × JEntry P.K) (List (Tab P.K)) (prodBitEncoding (stackBits P) (jEntryBits P))
    (stackBits P) :=
  let S := stackBits P
  let E := jEntryBits P
  let st : Program _ _ (prodBitEncoding S E) S := projectFirst S E
  let e : Program _ _ (prodBitEncoding S E) E := projectSecond S E
  let flag := (projectFirst boolBitEncoding K5).comp ((projectFirst _ _).comp e)
  let leafT := (projectSecond boolBitEncoding K5).comp ((projectFirst _ _).comp e)
  let sch := (projectFirst (listBitEncoding TL) _).comp ((projectSecond _ _).comp e)
  let tg := (projectSecond (listBitEncoding TL) _).comp ((projectSecond _ _).comp e)
  let T₂ := (getAt K5 []).comp ((constant _ NB 0).fanout st)
  let T₁ := (getAt K5 []).comp ((constant _ NB 1).fanout st)
  let cand := (candProgram P c).comp (sch.fanout (T₁.fanout T₂))
  let node := (coreProgram P conj c).comp (cand.fanout tg)
  let pushLeaf := (consFramedList K5).comp (leafT.fanout st)
  let pushNode := (consFramedList K5).comp (node.fanout ((dropPrefixFramedList K5 2).comp st))
  (selectByBool S).comp (flag.fanout (pushLeaf.fanout pushNode))

/-- The fold step at a leaf pushes the leaf table on the stack. -/
theorem joinStep_leaf (st : List (Tab P.K)) (T : Tab P.K) (x : List (List Term) × (List ℕ × ℕ)) :
    (joinStep P conj c).run (st, ((true, T), x)) = T :: st := by
  simp [joinStep]

/-- The fold step at a node pops the two top tables and pushes their join. -/
theorem joinStep_node (st : List (Tab P.K)) (T₁ T₂ : Tab P.K) (sch : List (List Term)) (tests : List ℕ) (gram : ℕ)
    (L : Tab P.K) :
    (joinStep P conj c).run (T₂ :: T₁ :: st, ((false, L), (sch, (tests, gram)))) =
      joinTables P conj c sch tests gram T₁ T₂ :: st := by
  simp [joinStep, joinTables]


/-- **The value of a tree**: the tables of its root. -/
def JTree.eval : JTree P.K → Tab P.K
  | .leaf T => T
  | .node sch tests gram l r => joinTables P conj c sch tests gram (JTree.eval l) (JTree.eval r)

/-- The values of all subtrees. -/
def JTree.evals : JTree P.K → List (Tab P.K)
  | .leaf T => [T]
  | .node sch tests gram l r => JTree.evals l ++ JTree.evals r ++ [joinTables P conj c sch tests gram (JTree.eval P conj c l) (JTree.eval P conj c r)]

/-- The list of evaluations of a tree has one entry per node of the tree. -/
theorem JTree.length_evals : ∀ t : JTree P.K, (t.evals P conj c).length = t.size
  | .leaf _ => rfl
  | .node _ _ _ l r => by
      simp [JTree.evals, JTree.size, JTree.length_evals l, JTree.length_evals r]
      omega
/-- **The fold over the entries of a tree pushes the tables of its root.** -/
theorem stateAfter_entries : ∀ (t : JTree P.K) (st : List (Tab P.K)),
    stateAfter (joinStep P conj c).run st t.entries = t.eval P conj c :: st
  | .leaf T, st => by
      simp [stateAfter, JTree.entries, JTree.eval, joinStep_leaf]
  | .node sch tests gram l r, st => by
      have hl := stateAfter_entries l st
      have hr := stateAfter_entries r (l.eval P conj c :: st)
      simp only [stateAfter] at hl hr ⊢
      simp only [JTree.entries, List.foldl_append, hl, hr, List.foldl_cons, List.foldl_nil, joinStep_node]
      rfl


/-- A prefix of `A ++ B` is a prefix of `A` or is `A` followed by a prefix of `B`. -/
theorem prefix_append_cases {α : Type} {l₁ A B : List α} (h : l₁ <+: A ++ B) :
    l₁ <+: A ∨ ∃ t, l₁ = A ++ t ∧ t <+: B := by
  obtain ⟨r, hr⟩ := h
  rcases List.append_eq_append_iff.mp hr with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · exact Or.inl ⟨a', h1.symm⟩
  · exact Or.inr ⟨c', h1, ⟨r, h2.symm⟩⟩

/-- The evaluation of a tree is among the evaluations of its nodes. -/
theorem JTree.eval_mem_evals : ∀ t : JTree P.K, t.eval P conj c ∈ t.evals P conj c
  | .leaf _ => by simp [JTree.eval, JTree.evals]
  | .node _ _ _ _ _ => by simp [JTree.eval, JTree.evals]

/-- **Every intermediate state is the start with some subtree values on top.** -/
theorem stateAfter_prefix : ∀ (t : JTree P.K) (st : List (Tab P.K)) (consumed : List (JEntry P.K)),
    consumed <+: t.entries →
      ∃ sub : List (Tab P.K), stateAfter (joinStep P conj c).run st consumed = sub ++ st ∧
        sub.Subperm (t.evals P conj c)
  | .leaf T, st, consumed, h => by
      rcases List.prefix_cons_iff.mp h with rfl | ⟨u, rfl, hu⟩
      · exact ⟨[], rfl, List.nil_subperm⟩
      · have hu' : u = [] := List.eq_nil_of_prefix_nil hu
        subst hu'
        exact ⟨[T], by simp [stateAfter, joinStep_leaf], List.Subperm.refl _⟩
  | .node sch tests gram l r, st, consumed, h => by
      simp only [JTree.entries] at h
      rcases List.prefix_concat_iff.mp h with hfull | hpre
      · refine ⟨[JTree.eval P conj c (.node sch tests gram l r)], ?_, ?_⟩
        · rw [hfull]
          exact stateAfter_entries P conj c (.node sch tests gram l r) st
        · exact List.Sublist.subperm (by simp [JTree.evals, JTree.eval])
      · rcases prefix_append_cases hpre with hl | ⟨u, rfl, hu⟩
        · obtain ⟨sub, hs, hp⟩ := stateAfter_prefix l st consumed hl
          exact ⟨sub, hs, hp.trans (List.Sublist.subperm (by simp [JTree.evals]))⟩
        · obtain ⟨sub, hs, hp⟩ := stateAfter_prefix r (l.eval P conj c :: st) u hu
          refine ⟨sub ++ [l.eval P conj c], ?_, ?_⟩
          · have hst : stateAfter (joinStep P conj c).run st (l.entries ++ u) =
                stateAfter (joinStep P conj c).run (stateAfter (joinStep P conj c).run st l.entries) u := by
              simp [stateAfter, List.foldl_append]
            rw [hst, stateAfter_entries, hs]
            simp
          · have h1 : (sub ++ [l.eval P conj c]).Subperm (r.evals P conj c ++ l.evals P conj c) :=
              hp.append (List.singleton_subperm_iff.mpr (JTree.eval_mem_evals P conj c l))
            refine h1.trans ?_
            refine (List.perm_append_comm.subperm).trans (List.Sublist.subperm ?_)
            simp [JTree.evals]

/-- **The states of the fold are bounded**: when the tables of every subtree have encoded size at most `B`,
every intermediate state from the empty stack has size at most `2 (N (B + 1) + 1)`. -/
theorem stateAfter_size_le (t : JTree P.K) (B : ℕ) (hB : ∀ T ∈ t.evals P conj c, (listBitEncoding K4).size T ≤ B)
    (consumed : List (JEntry P.K)) (h : consumed <+: t.entries) :
    (stackBits P).size (stateAfter (joinStep P conj c).run [] consumed) ≤ 2 * (t.size * (B + 1) + 1) := by
  obtain ⟨sub, hs, hp⟩ := stateAfter_prefix P conj c t [] consumed h
  rw [hs, List.append_nil]
  refine (listBitEncoding_size_le _ sub B fun T hT => hB T (hp.subset hT)).trans ?_
  have hlen : sub.length ≤ t.size := (JTree.length_evals P conj c t) ▸ hp.length_le
  have : sub.length * (B + 1) ≤ t.size * (B + 1) := Nat.mul_le_mul_right _ hlen
  omega

end SymPlGH.Evaluation.Odd.Record.JoinProg
