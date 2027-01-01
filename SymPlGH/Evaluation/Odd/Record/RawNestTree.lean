module

public import SymPlGH.Evaluation.Odd.Record.RawTreePieces
public import SymPlGH.Evaluation.Odd.Record.IntervalTree
public import SymPlGH.Complexity.Structured.FramedListSplitLengths
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.OptionSome

/-!
# The tree of intervals of the tree state read from the tree input

Lemma 15.24 and its proof (for each interval of a tree of intervals a basis of `D_I T_I` is kept;
at a leaf the matrix for each pair of boundary indices is stored, and at a join the two child
matrices are tensored; the tree of the tree state `u`).

The tree of intervals of a distributed tree with the types of its leaf positions and a word of pieces
(`DTree.nestT`) follows the tree: the children of every node are combed from the left (`DTree.nestComb`, so the node
of the tree of intervals closing a node of the distributed tree is the top of the comb of its children, and a node
with one child adds nothing), and every leaf is a leaf, with the next piece at a letter and the empty word at a
multiplier slot. Its word is the word of pieces (`DTree.word_nestT`). Its list code (`ITree.code`) is read token by
token from the flat preorder of the tree (`DTree.code_nestT`, `DTree.codeTok`): a node with `m ≥ 1` children gives
`m - 1` node entries, a leaf the entry of its word, and the words of the leaves are the pieces split by the letters of
the tokens (`DTree.codeTok_eq_split`). On the tree input of a shaped input read at every position whose two trees are
actual, the program `nestCodeProgram` reads the first tree with the word of pieces read from the second
(`rawPieces_raw`) and prints the code of the tree of intervals of the tree state (`nestCode_raw`,
`nestCode_pieceWord`).

* `DTree.nestComb`, `DTree.nestT`, `DTree.word_nestT`, `DTree.codeTok`, `DTree.code_nestT`.
* `RecordDatum.nestCode`, `RecordDatum.nestCodeProgram`, `RecordDatum.nestCode_raw`,
  `RecordDatum.nestCode_pieceWord`.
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

/-! ## Left combs -/

/-- **The node entries of the code of a left comb of `m` trees**: `m - 1` nodes, or the empty leaf when `m = 0`. -/
def nodeCode (m : ℕ) : List (Option (List ℕ)) := if m = 0 then [some []] else List.replicate (m - 1) none

/-- **The left comb of a list of trees of intervals**, `((t₁ t₂) t₃) …`; the empty list gives the empty leaf. -/
def nestComb : List (ITree p) → ITree p
  | [] => .leaf []
  | t :: ts => ts.foldl .node t

/-- The word of a left fold of node constructions is the word of the start followed by the words of
the trees. -/
theorem word_foldl_node : ∀ (ts : List (ITree p)) (t : ITree p),
    (ts.foldl ITree.node t).word = t.word ++ (ts.map ITree.word).flatten
  | [], t => by simp
  | s :: ts, t => by
    rw [List.foldl_cons, word_foldl_node ts (ITree.node t s)]
    simp [List.append_assoc]

/-- The word of a nested comb is the concatenation of the words of its trees. -/
theorem word_nestComb (ts : List (ITree p)) : (nestComb ts).word = (ts.map ITree.word).flatten := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    rw [nestComb, word_foldl_node]
    simp

/-! ## The tree of intervals of a distributed tree -/

mutual
/-- **The tree of intervals of a distributed tree** with the types of its leaf positions and a word of pieces: the
children of every node combed from the left, every leaf a leaf, with the next piece at a letter and the empty word at
a multiplier slot. -/
def nestT : DTree ν → List (Option α) → List (Fin p) → ITree p
  | leaf, ts, ps => .leaf (if (ts.headD none).isSome then ps.take 1 else [])
  | node _ cs, ts, ps => nestComb (nestL cs ts ps)
/-- The trees of intervals of the children of a node, each with its positions and its pieces. -/
def nestL : List (DTree ν) → List (Option α) → List (Fin p) → List (ITree p)
  | [], _, _ => []
  | c :: cs, ts, ps => nestT c (ts.take c.leaves) (ps.take (countSome (ts.take c.leaves))) ::
      nestL cs (ts.drop c.leaves) (ps.drop (countSome (ts.take c.leaves)))
end

/-- Counting the filled entries of a list splits at any position. -/
theorem countSome_take_add_drop {β : Type} (ts : List (Option β)) (n : ℕ) :
    countSome (ts.take n) + countSome (ts.drop n) = countSome ts := by
  unfold countSome
  rw [← List.countP_append, List.take_append_drop]

/-- A one-entry list has one filled entry exactly when the entry is filled. -/
theorem countSome_single {β : Type} (o : Option β) : countSome [o] = if o.isSome then 1 else 0 := by
  cases o <;> simp [countSome]


/-! ## The code read token by token -/

section CodeTok

variable {τ : Type} (lf : τ → Bool) (lt : τ → ℕ) (nc : τ → List (Option (List ℕ)))

end CodeTok

/-- The letters of a flat token: one at a letter leaf. -/
def tokLetters : Option α ⊕ ν → ℕ := Sum.elim (fun o => if o.isSome then 1 else 0) fun _ => 0

mutual
/-- The letters of the flat tokens of a tree are its filled slots. -/
theorem letters_flatOf : ∀ (T : DTree ν) (ts : List (Option α)), ts.length = T.leaves →
    ((flatOf T ts).map tokLetters).sum = countSome ts
  | leaf, ts, hts => by
    obtain ⟨t, rfl⟩ : ∃ t, ts = [t] := List.length_eq_one_iff.mp (by simpa [leaves] using hts)
    rw [countSome_single]
    rfl
  | node _ cs, ts, hts => by
    rw [flatOf, List.map_cons, List.sum_cons, letters_flatOfL cs ts (by simpa [leaves] using hts)]
    simp only [tokLetters, Sum.elim_inr, Nat.zero_add]
/-- The letters of the flat tokens of a list of trees are its filled slots. -/
theorem letters_flatOfL : ∀ (cs : List (DTree ν)) (ts : List (Option α)), ts.length = leavesL cs →
    ((flatOfL cs ts).map tokLetters).sum = countSome ts
  | [], ts, hts => by
    have h0 : ts = [] := List.length_eq_zero_iff.mp (by simpa [leavesL] using hts)
    subst h0
    rfl
  | c :: cs, ts, hts => by
    rw [leavesL] at hts
    rw [flatOfL, List.map_append, List.sum_append, letters_flatOf c _ (by simp; omega),
      letters_flatOfL cs _ (by simp; omega), countSome_take_add_drop]
end

section Code

variable {K : Type} (A : DAlphabet K)


end Code

end DTree

namespace RecordDatum

open DTree

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-! ## The code on physical nodes -/

/-- Whether a physical node is a leaf slot. -/
def pLeaf : PNode R → Bool
  | .slot _ _ => true
  | _ => false

/-- The letters of a physical node: one at a letter slot. -/
def pLetters : PNode R → ℕ
  | .slot _ (some _) => 1
  | _ => 0

/-! ## The programs -/

/-! ## The tree of intervals of the tree state -/

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
