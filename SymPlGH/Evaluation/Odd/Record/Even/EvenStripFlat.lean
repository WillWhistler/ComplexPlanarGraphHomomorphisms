module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRows
public import SymPlGH.Evaluation.Odd.Record.PassageWord

/-!
# The labels of the nested word subdivision

Lemma 14.37.

In the compressed expression a word subdivision is one strip coupon on its whole word, `gateFold W Q`, followed by the
identities of the far word `W.map far` and of the dual word `(W.map dualL).reverse` around the enlarged child; its probe
rows are those of the nested subdivision `nestStrip W Q C` (`LiftedLetters.mrow_strip_eq_nest`, at every right lift).
Here: the labels of the nested subdivision built from those of the child and fixed consistent labels of the gates
(`nestLab`, `nestLab_consistent`, `nestCLab_nestLab`), and two congruences: the probe row of a map depends only on its
term (`MultLines.prow_congr_termOf`), and the term of an expression retyped along an equality of its target words is
that of the expression (`heq_termOf_castTarget`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (castTarget)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

open RecordDatum

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The probe row of a map depends only on its term.** -/
theorem prow_congr_termOf {u v v' : List (Fin R.letters)} (e : Expr R.signature u v) (e' : Expr R.signature u v')
    (hv : v = v') (ℓ : Expr.Labels R.Perms R.readerCount e) (ℓ' : Expr.Labels R.Perms R.readerCount e')
    (he : HEq (R.termOf laws e ℓ) (R.termOf laws e' ℓ')) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (c : Fin M.blocks) :
    ML.prow e ℓ h sv ev c = ML.prow e' ℓ' h sv (ev.trans hv) c := by
  subst hv
  have he' : R.termOf laws e ℓ = R.termOf laws e' ℓ' := eq_of_heq he
  have hu : R.unitOf laws e ℓ = R.unitOf laws e' ℓ' := by
    show atUnit (R.regAlgebra laws) (R.termOf laws e ℓ) = atUnit (R.regAlgebra laws) (R.termOf laws e' ℓ')
    rw [he']
  funext p o q
  unfold MultLines.prow MultLines.trow
  rw [hu]

end MultLines

section Labels

variable (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    Expr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
  (gl : ∀ a Q, Expr.Labels R.Perms R.readerCount (gate a Q))

/-- **The labels of a nested subdivision** from the labels of its child and fixed labels of the gates, the inner nodes
carrying the labels that consistency forces. -/
def nestLab : ∀ (W Q : List (Fin R.letters)) {Y : List (Fin R.letters)} (C : Expr R.signature (innerPort nextPort W Q) Y),
    Expr.Labels R.Perms R.readerCount C → Expr.Labels R.Perms R.readerCount (nestStrip far dualL nextPort gate W Q C)
  | [], _, _, _, lC => lC
  | a :: W, Q, _, C, lC =>
      (R.topLabel (nestStrip far dualL nextPort gate W (nextPort a Q) C) (nestLab W (nextPort a Q) C lC) *
          R.topLabel (gate a Q) (gl a Q), gl a Q,
        (R.topLabel (nestStrip far dualL nextPort gate W (nextPort a Q) C) (nestLab W (nextPort a Q) C lC), 1,
          (R.topLabel (nestStrip far dualL nextPort gate W (nextPort a Q) C) (nestLab W (nextPort a Q) C lC),
            nestLab W (nextPort a Q) C lC, 1)))

/-- The nested labels of a word subdivision are consistent when the labels of the inner expression and of every gate
are consistent. -/
theorem nestLab_consistent (hgl : ∀ a Q, R.ConsistentNode laws (gate a Q) (gl a Q)) :
    ∀ (W Q : List (Fin R.letters)) {Y : List (Fin R.letters)} (C : Expr R.signature (innerPort nextPort W Q) Y)
      (lC : Expr.Labels R.Perms R.readerCount C), R.ConsistentNode laws C lC →
      R.ConsistentNode laws (nestStrip far dualL nextPort gate W Q C) (nestLab far dualL nextPort gate gl W Q C lC)
  | [], _, _, _, _, h => h
  | a :: W, Q, _, C, lC, h =>
      ⟨hgl a Q, ⟨rfl, ⟨nestLab_consistent hgl W (nextPort a Q) C lC h, rfl, (mul_one _).symm⟩, (one_mul _).symm⟩, rfl⟩

/-- Reading the inner labels back from the nested labels of a word subdivision gives the labels of the inner
expression. -/
theorem nestCLab_nestLab : ∀ (W Q : List (Fin R.letters)) {Y : List (Fin R.letters)}
    (C : Expr R.signature (innerPort nextPort W Q) Y) (lC : Expr.Labels R.Perms R.readerCount C),
    nestCLab far dualL nextPort gate W Q C (nestLab far dualL nextPort gate gl W Q C lC) = lC
  | [], _, _, _, _ => rfl
  | a :: W, Q, _, C, lC => nestCLab_nestLab W (nextPort a Q) C lC

end Labels

/-- The term of an expression retyped along an equality of its target words. -/
theorem heq_termOf_castTarget {u v v' : List (Fin R.letters)} (hv : v = v') (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount (castTarget hv e)) :
    ∃ ℓ₀ : Expr.Labels R.Perms R.readerCount e, (R.ConsistentNode laws (castTarget hv e) ℓ ↔ R.ConsistentNode laws e ℓ₀) ∧
      HEq (R.termOf laws (castTarget hv e) ℓ) (R.termOf laws e ℓ₀) := by
  subst hv
  exact ⟨ℓ, Iff.rfl, HEq.rfl⟩

end SymPlGH.Evaluation.Odd.Record
