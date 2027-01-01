module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairCarried

/-!
# The relations of the images of the pairs for the right actions (Section 15)

Lemmas 13.19 and 15.17 (the right action of a frame through the passage of
a carrier: the element passes the carrier and multiplies from the right).

For a family `F` of COPY codes on two sorts:

* `pairRightMul F p`: the right multiplication by a point of a pair, in the frame of one slot of each sort;
* `codePassOpened F Pcar s u`: an old code passing an opened word, its pair and then its cell word;
* `FrameChain.RelRight`, `FrameChain.RelMixOpened`, `FrameChain.RelCrossBack`: for maps `rel t` from the pairs to the
  new codes and isometries `emb t` of the new codes into their opened coordinates, the right multiplication by the
  image of a point of the pair is, in the opened coordinates, the pair passing the cell word, the right multiplication
  by the point in the frame of the pair, and the pair passing back; an old code passing a new code passes, in the
  opened coordinates, the pair and then the cell word; the image of the pair passing back through a new code is the
  pair passing back through the opened word of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open scoped Matrix Kronecker

section PairCrossRight

variable (F : CodeFamily Bool)

/-- **The right multiplication by a point of a pair**, in the frame of one slot of each sort, on the points of the
pairs. -/
def pairRightMul (p : F.X false × F.X true) : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ :=
  (rightMulM (F.frameMul ![false, true]) (fun x => if pairTupEquiv' F x = p then 1 else 0)).submatrix
    (pairTupEquiv' F).symm (pairTupEquiv' F).symm

variable {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))

/-- **An old code passing an opened word**: the code passes the pair of slots, then the cell word. -/
def codePassOpened (s : Bool) (u : Word L) :
    Matrix (((F.X false × F.X true) × Fine.wordTy Yl u) × (F.toFrob.code s).H)
      ((F.toFrob.code s).H × ((F.X false × F.X true) × Fine.wordTy Yl u)) ℂ :=
  successiveCarrierPassage (codePassPair F s) ((Fine.wordCar Pcar u).pass s)

end PairCrossRight

namespace FrameChain

section RelationsRight

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- The multiplication relation, right, at the codes satisfying `B`: the right multiplication by the image of a point
of the pair is, in the opened coordinates, the pair passing the cell word, the right multiplication by the point in
the frame of the pair, and the pair passing back, at every code `t` with `B t`. -/
def RelRightOn (B : τ → Prop) : Prop :=
  ∀ t, B t → ∀ p : F.X false × F.X true,
    emb t * frobeniusRightAction (G.code t).m (Matrix.of fun h (_ : Unit) => rel t h p) =
      (ofEquiv (eI t))ᴴ * ((slotPairPass (Fine.wordCar Pcar (lw t)))ᴴ *
        ((1 : Matrix (Fine.wordTy Yl (lw t)) (Fine.wordTy Yl (lw t)) ℂ) ⊗ₖ pairRightMul F p) *
        slotPairPass (Fine.wordCar Pcar (lw t))) * ofEquiv (eI t) * emb t * (G.code t).P

/-- The crossing relation, old codes through new codes: an old code passing a new code is, in the opened coordinates of
the new code, the old code passing its pair and then its cell word. -/
def RelMixOpened : Prop :=
  ∀ (s : Bool) t, (emb t ⊗ₖ (1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ)) * M.mix s t =
    (codePassOpened F Pcar s (lw t)).submatrix (Prod.map (eI t) id) (Prod.map id (eI t)) *
      ((1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ) ⊗ₖ emb t)

/-- The crossing relation, new codes, backwards: the image of the pair passing back through a new code is, in the
opened coordinates of the code, the opened word of the code passing the pair. -/
def RelCrossBack : Prop :=
  ∀ t' t, ((1 : Matrix (G.code t).H (G.code t).H ℂ) ⊗ₖ emb t') * (G.T t t')ᴴ *
      ((1 : Matrix (G.code t').H (G.code t').H ℂ) ⊗ₖ rel t) =
    (rel t ⊗ₖ (1 : Matrix (I t') (I t') ℂ)) *
      (openedPassPair F Pcar (lw t')).submatrix (Prod.map id (eI t')) (Prod.map (eI t') id) *
      (emb t' ⊗ₖ (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ))

variable {F G Pcar emb lw eI rel}

end RelationsRight

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
