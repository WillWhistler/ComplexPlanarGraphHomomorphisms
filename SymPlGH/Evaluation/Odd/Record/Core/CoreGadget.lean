module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreKernelMask
public import SymPlGH.Evaluation.Odd.Record.Core.CoreDoubledTyped
public import SymPlGH.Evaluation.Odd.Record.ProbePairKernel

/-!
# The pair test of a node at an enlarged port

Lemma 12.7 (the test `G(λ, μ) = Tr(M_λ M_μ)`, `M_λ = t_λ* S_λ t_λ`, read at the column `c`
on the outer block of the trace: positive exactly for parallel rows of one summand), Lemma 14.37
(the enlarged port `P_2`), Section 14 (the loops of a word over the reading block).

The test of a node `e : u → v` at a selected word of its output is the kernel test of the left-bent state of its doubled
read node `(e ; readsOn v) ; (e ; readsOn v)†`, enclosed in the loops of a word reaching the column. The outer block of
the left-bent state is the right region of the input word of `e`, the column of the enlarged port; the doubled node
contracts the output of each reading with itself, so the cross contraction of two readings is on the input word only.

The labels carry the edges of the mirror of the doubled node unreversed (`gadgetPre`), with the mask `gadgetMaskP`;
reversing it gives the labels of the doubled node (`twInvAt_gadgetPre`). By `twRecord_loopKernelOf_ne_zero_iff` the
record of the test is nonzero exactly when the kernel of the state is nonzero at the block of the loop.

* `LoopCaps.gadgetState`, `LoopCaps.gadgetMaskP`, `LoopCaps.gadgetPre`, `LoopCaps.twInvAt_gadgetPre`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (readsOn)

namespace LoopCaps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} (Mr : LiftMirrors R T.dim S mat)

/-- **The state of the pair test of a node** (Lemma 12.7): the left bend of the doubled read node of `e`. -/
abbrev gadgetState (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v) (hN : Mr.Good (LiftedLetters.readNodeE S e)) :
    Expr S [] (dualRev K.dual u ++ u) :=
  K.leftBentE u (T.doubledE Mr (LiftedLetters.readNodeE S e) hN)

/-- **The mask of the state of the pair test**: the edges of the mirror of the doubled node. -/
def gadgetMaskP (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v) : ℕ → Bool :=
  Expr.maskComp false (fun _ => false)
    (Expr.maskComp false (fun _ => false)
      (Expr.maskComp false (fun _ => false) (fun _ => true) (Expr.arity (LiftedLetters.readNodeE S e)))
      (Expr.arity (Expr.id (S := S) (dualRev K.dual u))))
    (Expr.arity (Bend.cupW K.dual K.cupE u))

/-- **The labels of the state of the pair test before the edges of the mirror are reversed**: the labels `ν` at the
cups, the labels of the read node, and their copies on its mirror. -/
abbrev gadgetPre (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v) (hN : Mr.Good (LiftedLetters.readNodeE S e))
    (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u))
    (ℓN : Expr.Labels R.Perms readers (LiftedLetters.readNodeE S e)) :
    Expr.Labels R.Perms readers (K.gadgetState Mr u e hN) :=
  K.leftBentLabels u (T.doubledE Mr (LiftedLetters.readNodeE S e) hN) ν
    ((1 : R.Perms), ℓN, Mr.adjLM (LiftedLetters.readNodeE S e) hN ℓN)

/-- The gadget mask at position `0` is `false`. -/
theorem gadgetMaskP_zero (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v) : K.gadgetMaskP u e 0 = false := rfl

/-- **Reversing the mask of the state gives the labels of the doubled node** (`doubledLabels`). -/
theorem twInvAt_gadgetPre (ρ : H) (u : List (Fin n)) {v : List (Fin n)} (e : Expr S u v)
    (hN : Mr.Good (LiftedLetters.readNodeE S e)) (ν : Expr.Labels R.Perms readers (Bend.cupW K.dual K.cupE u))
    (ℓN : Expr.Labels R.Perms readers (LiftedLetters.readNodeE S e)) :
    Expr.twInvAt T.σ act ρ (K.gadgetState Mr u e hN) (K.gadgetMaskP u e) (K.gadgetPre Mr u e hN ν ℓN) =
      K.leftBentLabels u (T.doubledE Mr (LiftedLetters.readNodeE S e) hN) ν
        (T.doubledLabels act Mr ρ (LiftedLetters.readNodeE S e) hN ℓN) := by
  unfold gadgetMaskP
  rw [Expr.twInvAt_comp_maskComp, Expr.twInvAt_unmasked, Expr.twInvAt_tensor_maskComp, Expr.twInvAt_unmasked,
    Expr.twInvAt_comp_maskComp, Expr.twInvAt_unmasked]
  rfl

end LoopCaps

end SymPlGH.Evaluation.Odd.Record
