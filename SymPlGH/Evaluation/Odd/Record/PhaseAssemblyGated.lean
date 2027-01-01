module

public import SymPlGH.Evaluation.Odd.Record.PhaseProgramStatement
public import SymPlGH.Evaluation.Odd.Record.Entry
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Statement.CoefficientFieldEmbedding

/-!
# The entry program of the record from the gated tree program

See Section 15.

The token word of an expression of the flat shape is read once: one program decodes the labels,
tests the gate (`k = 1 ∧ g' g = 1`) and prints the tree input of the shaped input, or returns `none`; it
returns `none` only where the entry vanishes. With the program of Lemma 15.24 and the retraction of the
embedding `ι: L → L′` this is the entry program.

* `PhaseTreesValid E`: the tree inputs of gated shaped inputs are well formed.
* `PhaseTreesGated P code E`: the gated tree program; `PhaseTreesGatedOn P code E D` on a domain `D` of
  shaped inputs, a gated tree program on the domain of all inputs (`PhaseTreesGatedOn.toGated`).
* `recordEntryProgram_of_phase'`: the entry program from the gated tree program, the program of
  Lemma 15.24 and the retraction.
* `recordEntryExistsV_of_phase'`: `RecordEntryExistsV` from, for every verification datum, phase data
  with a tree format satisfying the realization condition, the gated tree program and the program of
  Lemma 15.24.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open SymPlGH.Evaluation.Odd.Phase (PhysTreeInput PhysTreeValid physTreeInputBits PhysPhaseProgram
  physTreeCoefficient)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- Equal token words give equal closed expressions. -/
theorem eq_of_tokens_eq {e e' : Expr R.signature [] []} (h : e.tokens = e'.tokens) : e = e' := by
  have h1 := decodeTokens_tokens (S := R.signature) e
  rw [h, decodeTokens_tokens] at h1
  simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h1
  exact h1.symm

/-- **The gated tree program on a domain of shaped inputs**: on the token word of an expression of the flat
shape whose shaped inputs lie in the domain `D`, and a tuple, it returns `none` only where the entry vanishes,
and otherwise the tree input of a shaped input of the domain passing the gate whose token word and labels are
the input. -/
def PhaseTreesGatedOn (P : PhaseRecipe R laws) {d : ℕ} (code : R.Perms ↪ Fin d) (E : TreeEncoding P)
    (D : ShapedInput R → Prop) : Prop :=
  ∃ program : Program (List ExprToken × List (Fin d))
      (Option (PhysTreeInput (F := E.frame) E.T P.spinors.size))
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
      (optionBitEncoding (physTreeInputBits (F := E.frame) E.T P.spinors.size)),
    ∀ (e : Expr R.signature [] []), Bend.FlatRecordShape e → (∀ x : ShapedInput R, x.expr = e → D x) →
      ∀ z : Fin (Expr.arity e) → Fin d,
      (program.run (e.tokens, List.ofFn z) = none →
        Expr.tupleRecord code (R.recordOf laws e) z = 0) ∧
      (∀ raw, program.run (e.tokens, List.ofFn z) = some raw → ∃ x : ShapedInput R, D x ∧ x.gate ∧
        ∃ z' : Fin (Expr.arity x.expr) → Fin d, (e.tokens, List.ofFn z) = (x.expr.tokens, List.ofFn z') ∧
          Expr.decode code x.expr (List.ofFn z') = some (x.labels, []) ∧ raw = E.raw x)

end SymPlGH.Evaluation.Odd.Record
