module

public import SymPlGH.Evaluation.Odd.Record.TermRules
public import SymPlGH.Evaluation.Odd.Record.Verification
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal

/-!
# The term of a juxtaposition of states

Lemma 13.27 (at fixed labels the resolution of a reference edge selects the
twist), Theorem 15.20 (juxtapositions joined by unit edges).

At fixed labels the term of `s ⊗ s'` for two states is the tensor product of their terms when the
label of its reference edge is the product of their top labels, and zero otherwise
(`termOf_tensor_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The term of every expression is left linear. -/
theorem leftLinear_termOf' {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : R.LeftLinear (termOf R laws e ℓ) :=
  R.term_leftLinear laws e ℓ

/-- **The term of a juxtaposition of two states.** -/
theorem termOf_tensor_state {w w' : List (Fin R.letters)} (s : Expr R.signature [] w)
    (s' : Expr R.signature [] w') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor s s')) :
    termOf R laws (Expr.tensor s s') ℓ =
      if R.topLabel s ℓ.2.1 * R.topLabel s' ℓ.2.2 = ℓ.1 then
        (RecordDatum.otensor laws (termOf R laws s ℓ.2.1) (termOf R laws s' ℓ.2.2) : R.OMap [] (w ++ w'))
      else 0 := by
  have hA : atUnit (R.regAlgebra laws) (termOf R laws (Expr.tensor s s') ℓ) =
      if R.topLabel s ℓ.2.1 * R.topLabel s' ℓ.2.2 = ℓ.1 then
        atUnit (R.regAlgebra laws) (RecordDatum.otensor laws (termOf R laws s ℓ.2.1) (termOf R laws s' ℓ.2.2) :
          R.OMap [] (w ++ w'))
      else 0 := by
    have h := R.atUnit_term_tensor laws s s' ℓ
    rw [RecordDatum.atUnit_otensor, R.tensorConj_eq_loop laws]
    exact h
  rw [R.eq_leftExtend_atUnit laws (leftLinear_termOf' laws _ ℓ), hA]
  split_ifs
  · exact (R.eq_leftExtend_atUnit laws (RecordDatum.leftLinear_otensor laws _ _)).symm
  · exact R.leftExtend_zero laws


end SymPlGH.Evaluation.Odd.Record
