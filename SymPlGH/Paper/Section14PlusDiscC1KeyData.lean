module

public import SymPlGH.Paper.Section14PlusDiscC1Hyps

/-!
# The data of a key of Rule 1 read at the code of its body (Lemma 14.50, in the proof of Lemma 14.36)

Let the expression of a key of Rule 1 be the composite `comp eΛ eb` of a local tensor in its port `eΛ : u → w` and the
juxtaposition `eb : w → v` of its body `b`, with labels `μ` and front numbers `tw`, and let the arrangement of `b` on
`eb` have the code `a` (`arrOf hw lw b eb = some a`). The data of the facts of `Section14PlusDiscC1Hyps` are read along
the equality of the arrangement with the decoded code (`arrOf_decode`):

* `c1KeyL₀`, `c1KeyT₀`: the code;
* `c1KeyLam`, `c1KeyMuLam`, `c1KeyTop`: the local tensor `Λ'` on the source of the decoded arrangement, its labels and
  the list at the top of the composite;
* `c1KeyLab`, `c1KeyFill`: the local labels and the filling of the decoded arrangement (`c1LocalOf`, `c1FillingOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite (Body Disc)

section Data

variable {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {G : Type} {W A : Type}

/-- An expression read on an equal output word. -/
def castOut {u w w' : List (Fin n)} (h : w = w') (e : Expr S u w) : Expr S u w' := h ▸ e

/-- The labels of an expression read on an equal output word. -/
def castOutLab {u w w' : List (Fin n)} (h : w = w') (e : Expr S u w) (μ : Expr.Labels G readers e) :
    Expr.Labels G readers (castOut h e) := by
  subst h
  exact μ

variable (hw : Disc W A → List (Fin n) × List (Fin n)) (lw : List W → List (Fin n)) (b : Body W A)
  {u w v : List (Fin n)} (eΛ : Expr S u w) (eb : Expr S w v) {a : ArrCode n} (harr : arrOf hw lw b eb = some a)

/-- The first part of the code of the body. -/
def c1KeyL₀ (a : ArrCode n) : List (ArrItem n) := a.1

/-- The last leg of the code of the body. -/
def c1KeyT₀ (a : ArrCode n) : List (List (Fin n)) := a.2

include harr in
/-- The source of the decoded arrangement is the source of the body. -/
theorem c1Key_src : w = (decodeArr S a.1 a.2).1 :=
  (congrArg Sigma.fst (arrOf_decode hw lw b eb harr)).symm

/-- **The local tensor in its port on the source of the decoded arrangement.** -/
def c1KeyLam : Expr S u (decodeArr S a.1 a.2).1 := castOut (c1Key_src hw lw b eb harr) eΛ

/-- **The labels of the local tensor** at labels `μ` of the composite. -/
def c1KeyMuLam (μ : Expr.Labels G readers (Expr.comp eΛ eb)) :
    Expr.Labels G readers (c1KeyLam hw lw b eΛ eb harr) :=
  castOutLab (c1Key_src hw lw b eb harr) eΛ μ.2.1

/-- **The list at the top of the composite.** -/
def c1KeyTop (μ : Expr.Labels G readers (Expr.comp eΛ eb)) : G := μ.1

/-- **The local labels of the decoded arrangement** at labels `μ` of the composite and numbers `tw` of its front. -/
def c1KeyLab (μ : Expr.Labels G readers (Expr.comp eΛ eb)) (tw : TSel readers) (htw : tw.letters = v) :
    (decodeArr S a.1 a.2).2.2.Local readers G :=
  cast (congrArg (fun p : Σ u v : List (Fin n), C1Front S u v => p.2.2.Local readers G)
    (arrOf_decode hw lw b eb harr).symm) (c1LocalOf b eb μ.2.2 tw htw)

/-- **The filling of the decoded arrangement** at labels `μ` of the composite. -/
def c1KeyFill (μ : Expr.Labels G readers (Expr.comp eΛ eb)) : (decodeArr S a.1 a.2).2.2.Filling readers G :=
  cast (congrArg (fun p : Σ u v : List (Fin n), C1Front S u v => p.2.2.Filling readers G)
    (arrOf_decode hw lw b eb harr).symm) (c1FillingOf b eb μ.2.2)

end Data

end SymPlGH.Paper.Section14Record
