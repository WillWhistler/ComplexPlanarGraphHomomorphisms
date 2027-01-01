module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairWord

/-!
# The images of the pairs in front of a word, a pair passing old slots, and the merge of a pair (Section 15)

Lemma 15.17 and Section 13.

For maps `rel t` from the points of a pair (one slot of each sort of the outer codes) to the new code `t`:

* `FrameChain.relFront`: the image of a pair in front of a word, beside the identity of the word;
  `FrameChain.midRel`: the same after a first part of the word;
* `FrameChain.pairPass`: a pair passing the slots of a tuple of old codes, slot by slot;
* `FrameChain.pairMerge`: the merge of a pair into the pair at `j` of `n` pairs, the left multiplication of the frame
  of the pairs by the point of the pair at `j`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

namespace FrameChain

section OldCross

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)

/-- The points of a new code as the points of its code in the family of both. -/
def newCodePt (t : τ) : (G.code t).H ≃ ((F.toFrob.sum G M).code (Sum.inr t)).H := Equiv.refl _

/-- **The image of the pair in front of a word**: `rel t` from the two old letters of a pair to the new letter `t`,
beside the identity of the word. -/
def relFront (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) (t : τ) (w : List (Bool ⊕ τ)) :
    Matrix ((F.toFrob.sum G M).word (Sum.inr t :: w))
      ((F.toFrob.sum G M).word (Sum.inl false :: Sum.inl true :: w)) ℂ :=
  Matrix.of fun m m' => rel t ((newCodePt F G M t).symm (wordHeadEquiv _ _ w m).1)
      ((oldPoint F G M false).symm (wordHeadEquiv _ _ _ m').1,
        (oldPoint F G M true).symm (wordHeadEquiv _ _ w (wordHeadEquiv _ _ _ m').2).1) *
    (F.toFrob.sum G M).wordProj w (wordHeadEquiv _ _ w m).2 (wordHeadEquiv _ _ w (wordHeadEquiv _ _ _ m').2).2

/-- **The image of the pair after a first part of a word**: the identity of the first part beside `relFront`. -/
def midRel (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) (t : τ) (u r : List (Bool ⊕ τ)) :
    Matrix ((F.toFrob.sum G M).word (u ++ Sum.inr t :: r))
      ((F.toFrob.sum G M).word (u ++ Sum.inl false :: Sum.inl true :: r)) ℂ :=
  wordKron (1 : Matrix ((F.toFrob.sum G M).word u) ((F.toFrob.sum G M).word u) ℂ) (relFront F G M rel t r)

/-- **A pair passing the slots of a tuple of old codes**, slot by slot from the first: at each slot the slot of sort
`true` of the pair crosses first, then that of sort `false`. -/
def pairPass : ∀ {N : ℕ} (s : Fin N → Bool),
    Matrix (F.Tup s × (F.X false × F.X true)) ((F.X false × F.X true) × F.Tup s) ℂ
  | 0, _ => Matrix.of fun xp py => if xp.2 = py.1 then 1 else 0
  | _ + 1, s => Matrix.of fun xp py => ∑ p₁ : F.X false × F.X true,
      successiveCablePassage (F.cross false (s 0)) (F.cross true (s 0)) (xp.1 0, p₁) (py.1, py.2 0) *
        pairPass (fun i => s i.succ) (Fin.tail xp.1, xp.2) (p₁, Fin.tail py.2)

end OldCross

section PairMerge

variable (F : CodeFamily Bool)

/-- **The merge of a pair into the pair at `j` of `n` pairs**: the left multiplication of the frame of the pairs by
the point of the pair at `j`, on the points of the pairs. -/
def pairMerge (n : ℕ) (j : Fin n) :
    Matrix (Fin n → F.X false × F.X true) ((F.X false × F.X true) × (Fin n → F.X false × F.X true)) ℂ :=
  Matrix.of fun f' pf => leftMulM (F.frameMul (pairSlotSorts n))
    (fun x => if (pairSlotTupEquiv F n x) j = pf.1 then 1 else 0)
    ((pairSlotTupEquiv F n).symm f') ((pairSlotTupEquiv F n).symm pf.2)

end PairMerge

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
