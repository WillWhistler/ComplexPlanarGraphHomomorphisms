module

public import SymPlGH.Evaluation.Odd.Record.ActionGraphTest
public import SymPlGH.Even.Direct.Route.RouteActionGraph

/-!
# The permitted lists and their graphs are supports (Section 14.10)

Section 14.10 of the paper restricts the list of every leaf to its *permitted lists*, the lists at which the
leaf has a nonzero column at a summand reached from the base point, and shows in
Lemma 14.53: (a) the permitted lists are the support of the table of a diagram of the scheme,
the leaf glued to its mirror image and enclosed in the loop of the string that separates it from the exterior;
(b) for every wire, so are the triples of a permitted list, a number of the wire and its image, read by one
further comparison at the edge of the leaf; both are therefore preserved.

In the library the permitted lists of a coupon `k` at a class `β` are `LiftedLetters.permitted`; the test of (a)
is `LoopCaps.permTestE` (the kernel test of the bent coupon in the unselected loops of a word reaching the class),
read at the coordinate `LoopCaps.permTestCoord` of the coupon; the test of (b) is `LoopCaps.agTestE`, with a probe
letter read below the coupon and beside it, at the coordinates `LoopCaps.agCoordR₁`, `LoopCaps.agCoordR₂`.

* `permitted_iff_permTest`: **(a)** a list is permitted exactly when it is the list at the coupon of a labelling
  of the test with a nonzero record;
* `actionGraph_iff_agTest`: **(b)** a list, a reader slot below and a reader slot beside the coupon are the codes of
  a labelling of the test of the graph with a nonzero record exactly when the list is permitted and the second
  slot is the image of the first under the list;
* `permittedLists_preserved`, `permittedGraphs_preserved`: **both are preserved** at the route
  (`routePermitted_preserved`, `routeActionGraph_preserved`), the records of the tests being members of the family
  of the labelled frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PermittedSupports

open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) (Mr : LiftMirrors R T.dim S mat)
  {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  (M : MoritaLines R laws) {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **(a): the permitted lists are a support** (Section 14.10): a list `g` is a permitted list of the coupon `k`
at the class `β` exactly when some labelling of the test of the permitted lists (the bent coupon glued to its
mirror, in the loops of a word `W` reaching the class) has `g` at the coupon and a nonzero record, at the labels
with the edges of the mirrors reversed. -/
theorem permitted_iff_permTest (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (k : Fin S.coupons)
    (w : List (Fin n)) (hw : dualRev K.dual w = S.input k) (hP : Mr.Good (Expr.bentE K.dual K.cupE k w hw))
    (β : T.ExtClass M) (W : List (Fin n))
    (hW : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root T M) =
      LiftedLetters.ExtClass.word (S.input k) β)
    (g : R.Perms) :
    g ∈ T.permitted M mat A readers (T.liftedReader readers hreaders) k β ↔
      ∃ ℓ : Expr.Labels R.Perms readers (K.permTestE Mr k w hw hP W),
        Expr.codeTuple code hr (K.permTestE Mr k w hw hP W) ℓ (K.permTestCoord Mr k w hw hP W) = code g ∧
        twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.permTestE Mr k w hw hP W)
          (Expr.twInvAt T.σ act 1 (K.permTestE Mr k w hw hP W) (K.permTestMask Mr k w hw hP W) ℓ) ≠ 0 :=
  ⟨fun hg => K.exists_permTest_of_mem_permitted Mr M hA hT code hr k w hw hP β W hW g hg,
    fun ⟨ℓ, hc, hF⟩ => K.mem_permitted_of_permTest Mr M hA hT code hr k w hw hP β W hW ℓ hF g hc⟩

/-- **(b): the graphs of the permitted lists are supports** (Section 14.10): for a probe letter `a` whose readers
have lines ending at every block, a list `g` and reader slots `i` (below the coupon) and `j` (beside it) are the
codes of a labelling of the test of the graph with a nonzero record exactly when `g` is permitted and `j` is the
image of `i` under `g`, read at the lift of the probe. -/
theorem actionGraph_iff_agTest (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T readers hreaders) (hdim : ∀ a, 0 < T.dim a) (a : Fin n) (k : Fin S.coupons)
    (w : List (Fin n)) (hw : dualRev K.dual w = S.input k) (X : List (Fin n)) (hP : Mr.Good (K.agState a k w hw X))
    (β : T.ExtClass M) (W : List (Fin n))
    (hW : LiftedLetters.ExtClass.word W (LiftedLetters.ExtClass.root T M) =
      LiftedLetters.ExtClass.word (S.input k) β)
    (hTot : ∀ (l : H) (j : Fin (readers a)) (b : Fin M.blocks),
      ∃ b', 0 < M.mult (T.lo l a) (Fin.cast (hreaders l a).symm j) b' b)
    (g : R.Perms) (i j : Fin (readers a)) :
    (∃ ℓ : Expr.Labels R.Perms readers (K.agTestE Mr a k w hw X hP W),
      Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) ℓ (K.agCoordK Mr a k w hw X hP W) = code g ∧
      (Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) ℓ (K.agCoordR₁ Mr a k w hw X hP W)).val = i.val ∧
      (Expr.codeTuple code hr (K.agTestE Mr a k w hw X hP W) ℓ (K.agCoordR₂ Mr a k w hw X hP W)).val = j.val ∧
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (K.agTestE Mr a k w hw X hP W)
        (Expr.twInvAt T.σ act 1 (K.agTestE Mr a k w hw X hP W) (K.agTestMask Mr a k w hw X hP W) ℓ) ≠ 0) ↔
    g ∈ T.permitted M mat A readers (T.liftedReader readers hreaders) k β ∧
      j = T.moveReader hreaders g (leftLift T.σ [a] (leftLift T.σ (X ++ (S.output k ++ w)) (leftLift T.σ W 1))) a
        i := by
  constructor
  · rintro ⟨ℓ, hg, hi, hj, hF⟩
    exact K.mem_actionGraph_of_agTest Mr code hr M hA hT hR a k w hw X hP β W hW ℓ hF g i j hg hi hj
  · rintro ⟨hg, rfl⟩
    exact K.exists_agTest_of_mem_actionGraph Mr code hr M hA hT hR hdim a k w hw X hP β W hW hTot g hg i

/-- **The permitted lists of the route are preserved** (Section 14.10, the conclusion of (a)): every operation
preserving the supports of the members of the family of the labelled frame preserves the slot blocks of the
permitted lists of every coupon at every class. -/
alias permittedLists_preserved := SymPlGH.Record.Direct.routePermitted_preserved

/-- **The graphs of the permitted lists of the route are preserved** (Section 14.10, the conclusion of (b)): every
operation preserving the supports of the members of the family of the labelled frame preserves the action graph of
the permitted lists of every coupon at every class, at every sort read by the read letters at the lifts. -/
alias permittedGraphs_preserved := SymPlGH.Record.Direct.routeActionGraph_preserved

end SymPlGH.Paper.PermittedSupports
