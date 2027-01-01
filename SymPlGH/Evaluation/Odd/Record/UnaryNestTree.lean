module

public import SymPlGH.Evaluation.Odd.Record.RawNestTree

/-!
# The tree of intervals with a join at every node with one child

See Section 15.

`DTree.nestU` is the tree of intervals of a distributed tree in which every node is closed by joins of its own: the
children of a node with at least two children are combed from the left, as in `DTree.nestT`; a node with one child is
the join of the empty word with the tree of its child; a node without children and a multiplier slot are leaves on the
empty word. The coefficients of every node then sit at its own joins, and the joins with the empty word are those of
the node families of `NodeFamily`. Its word is the word of pieces (`DTree.word_nestU`) and its list code is read token
by token from the flat preorder (`DTree.code_nestU`): a node with `m` children gives the empty leaf for `m = 0`, a join
and the empty leaf for `m = 1`, and the `m - 1` joins of its comb otherwise (`DTree.nodeCodeU`). On the tree input of a
shaped input read at every position whose two trees are actual, `nestCodeUProgram` prints the code of this tree of
intervals of the tree state (`nestCodeU_pieceWord`).

* `DTree.nodeCodeU`, `DTree.nestU`, `DTree.word_nestU`, `DTree.code_nestU`.
* `RecordDatum.nestCodeU`, `RecordDatum.nestCodeOfProgramU`, `RecordDatum.nestCodeUProgram`,
  `RecordDatum.nestCodeU_pieceWord`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PTree PhysTreeInput physTreeInputBits)

local notation "NL" => listBitEncoding natBitEncoding

namespace DTree

variable {ν α : Type} {p : ℕ}

mutual
/-- **The tree of intervals with a join at every node with one child**: a node with one child is the join of the
empty word with the tree of its child, a node without children is the empty leaf, the children of a node with at least
two children are combed from the left; a leaf is a leaf, with the next piece at a letter and the empty word at a
multiplier slot. -/
def nestU : DTree ν → List (Option α) → List (Fin p) → ITree p
  | leaf, ts, ps => .leaf (if (ts.headD none).isSome then ps.take 1 else [])
  | node _ [], _, _ => .leaf []
  | node _ [c], ts, ps =>
      .node (.leaf []) (nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))))
  | node _ (c₁ :: c₂ :: cs), ts, ps => nestComb (nestUL (c₁ :: c₂ :: cs) ts ps)
/-- The trees of intervals with one-child joins of the children of a node. -/
def nestUL : List (DTree ν) → List (Option α) → List (Fin p) → List (ITree p)
  | [], _, _ => []
  | c :: cs, ts, ps => nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))) ::
      nestUL cs (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves)))
end

mutual
/-- **The word of the tree of intervals with one-child joins is the word of pieces.** -/
theorem word_nestU : ∀ (T : DTree ν) (ts : List (Option α)) (ps : List (Fin p)), ts.length = T.leaves →
    ps.length = countSome ts → (nestU T ts ps).word = ps
  | leaf, ts, ps, hts, hps => by
    obtain ⟨t, rfl⟩ : ∃ t, ts = [t] := List.length_eq_one_iff.mp (by simpa [leaves] using hts)
    rw [countSome_single] at hps
    cases t with
    | none =>
      have h0 : ps = [] := List.length_eq_zero_iff.mp (by simpa using hps)
      subst h0
      rfl
    | some a =>
      have h1 : ps.length ≤ 1 := by simp at hps; omega
      simp only [nestU, List.headD_cons, Option.isSome_some, ite_true, ITree.word_leaf]
      exact List.take_of_length_le h1
  | node _ [], ts, ps, hts, hps => by
    have h0 : ts = [] := List.length_eq_zero_iff.mp (by simpa [leaves, leavesL] using hts)
    subst h0
    have h1 : ps = [] := List.length_eq_zero_iff.mp (by simpa [countSome] using hps)
    subst h1
    rfl
  | node _ [c], ts, ps, hts, hps => by
    have hlc : ts.length = c.leaves := by simpa [leaves, leavesL] using hts
    have htk : ts.take c.leaves = ts := List.take_of_length_le (by omega)
    change [] ++ (nestU c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves)))).word = ps
    rw [List.nil_append, htk, List.take_of_length_le (by omega)]
    exact word_nestU c ts ps hlc hps
  | node _ (c₁ :: c₂ :: cs), ts, ps, hts, hps => by
    rw [nestU, word_nestComb]
    exact word_nestUL (c₁ :: c₂ :: cs) ts ps (by simpa [leaves] using hts) hps
/-- The words of the unary nested trees concatenate to the pieces. -/
theorem word_nestUL : ∀ (cs : List (DTree ν)) (ts : List (Option α)) (ps : List (Fin p)), ts.length = leavesL cs →
    ps.length = countSome ts → ((nestUL cs ts ps).map ITree.word).flatten = ps
  | [], ts, ps, hts, hps => by
    have h0 : ts = [] := List.length_eq_zero_iff.mp (by simpa [leavesL] using hts)
    subst h0
    have h1 : ps = [] := List.length_eq_zero_iff.mp (by simpa [countSome] using hps)
    subst h1
    rfl
  | c :: cs, ts, ps, hts, hps => by
    have hsplit := countSome_take_add_drop ts c.leaves
    rw [leavesL] at hts
    rw [nestUL, List.map_cons, List.flatten_cons,
      word_nestU c _ _ (by simp; omega) (by simp; omega),
      word_nestUL cs _ _ (by simp; omega) (by simp; omega), List.take_append_drop]
end

section Code

variable {K : Type} (A : DAlphabet K)


end Code

end DTree

namespace RecordDatum

open DTree

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-! ## The programs -/

/-! ## The tree of intervals of the tree state -/

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
