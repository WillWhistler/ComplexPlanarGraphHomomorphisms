module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreLeftBent
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftAdjoint
public import SymPlGH.Evaluation.Odd.Record.ProbeBend

/-!
# The doubled test of a node in the labelled frame

Section 14 (the test `M_λ = t_λ* S_λ t_λ`, each reading contracted with its own reader
layer), Lemma 14.37 (the doubled row `x x^*` read off the doubled test), read in the labelled
frame of Section 14.

The read node of an expression `e : u → v` at a selected word `tv` of its output is `e ; readsOn v` with the slots of
`tv` at the readers (`readNodeE`); its value at the unit is the selection of `tv` at the left lift of `v` after the
value of `e` (`unitL_readNode`). The doubled node of an expression `N` with mirrors is `N ; N†` (`doubledE`), at the
labels of `N` and the reversed labels of the adjoint expression, with the list `1` at its root (`doubledLabels`): its
value at the unit is `N† N` (`unitL_doubledE`, from `unitL_adjE`), at every right lift and every labelling of `N`. The
doubled node of the read node is the doubled test `t* S t` of Lemma 12.7 at the twist `1`: the cross contraction of two
readings in the trace `Tr(M_λ M_μ)` is on the input word only.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (readsOn)
open scoped BigOperators Kronecker

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

variable (S) in
/-- **The read node** of an expression: the expression followed by the layer of readers of its output word. -/
abbrev readNodeE {u v : List (Fin n)} (e : Expr S u v) : Expr S u v := Expr.comp e (readsOn (S := S) v)

/-- **The labels of the read node** at a selected word `tv` of the output: the labels of the expression, the slots of
`tv` at the readers, the top list of the expression at the root. -/
abbrev readNodeLabels {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (tv : TSel readers)
    (htv : tv.letters = v) : Expr.Labels R.Perms readers (readNodeE S e) :=
  (Expr.top e ℓ, ℓ, Expr.selReadsLabelsOn v tv htv)

/-- **The value of the read node** (Lemma 14.34): the selection of `tv` at the left lift of the output word after the
value of the expression. -/
theorem unitL_readNode (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (tv : TSel readers) (htv : tv.letters = v) :
    T.unitL laws mat A readers hreaders ρ (readNodeE S e) (readNodeLabels e ℓ tv htv) =
      T.selAtL laws v (leftLift T.σ v ρ) tv.pos * T.unitL laws mat A readers hreaders ρ e ℓ := by
  rw [T.unitL_comp_ite hA ρ e (readsOn (S := S) v) (Expr.top e ℓ) ℓ (Expr.selReadsLabelsOn v tv htv),
    Expr.top_selReadsLabelsOn, nodeTwist_self, RecordDatum.one_act laws hA, one_mul, ite_eq_left rfl,
    T.unitL_selReadsLabelsOn hA hT v tv htv ρ]

variable (M : LiftMirrors R T.dim S mat)

/-- **The doubled node** of an expression with mirrors: `N ; N†`. -/
abbrev doubledE {u v : List (Fin n)} (N : Expr S u v) (hN : M.Good N) : Expr S u u := Expr.comp N (M.adjE N hN)

variable (act) in
/-- **The labels of the doubled node** at a right lift: the labels of `N`, the labels of the adjoint expression with
every edge reversed at its twist, and the list `1` at the root. -/
abbrev doubledLabels (ρ : H) {u v : List (Fin n)} (N : Expr S u v) (hN : M.Good N)
    (ℓ : Expr.Labels R.Perms readers N) : Expr.Labels R.Perms readers (T.doubledE M N hN) :=
  ((1 : R.Perms), ℓ, Expr.twInvAt T.σ act ρ (M.adjE N hN) (fun _ => true) (M.adjLM N hN ℓ))

/-- **The value of the doubled node is `N† N`** (Lemma 12.7: `M_λ = t_λ* S_λ t_λ`): at every right
lift and every labelling
of `N`, the labels of the doubled node are consistent (the root of the reversed adjoint carries the inverse of the top
list of `N` at the reversed twist) and its value at the unit is the adjoint of the value of `N` times the value. -/
theorem unitL_doubledE (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v : List (Fin n)}
    (N : Expr S u v) (hN : M.Good N) (ℓ : Expr.Labels R.Perms readers N) :
    T.unitL laws mat A readers hreaders ρ (T.doubledE M N hN) (T.doubledLabels act M ρ N hN ℓ) =
      R.adj (T.unitL laws mat A readers hreaders ρ N ℓ) * T.unitL laws mat A readers hreaders ρ N ℓ := by
  have hk : Expr.top (M.adjE N hN) (Expr.twInvAt T.σ act ρ (M.adjE N hN) (fun _ => true) (M.adjLM N hN ℓ)) *
      act (nodeTwist T.σ v u ρ) (Expr.top N ℓ) = 1 := by
    rw [T.top_adjE M ρ N hN ℓ, RecordDatum.act_inv laws hA, inv_mul_cancel]
  rw [T.unitL_comp_ite hA ρ N (M.adjE N hN) 1 ℓ _, ite_eq_left hk, T.unitL_adjE M hA hT ρ N hN ℓ]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
