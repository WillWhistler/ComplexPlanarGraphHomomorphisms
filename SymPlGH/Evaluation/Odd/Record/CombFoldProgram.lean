module

public import SymPlGH.Evaluation.Odd.Record.CombCap
public import SymPlGH.Evaluation.Odd.Record.CombEntriesProgram
public import SymPlGH.Complexity.Structured.FixedNaturalPolynomialEval
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# The fold of the comb as a program

See Section 14.

The program prints the entries of the comb from the pairs of a word and its labels (`combEntriesProgram`), computes the cap
`2 (n (K (n + 1)^K + 1) + 1)` from the number `n` of entries (`combCapProgram`), and runs the capped fold of the comb on the
entries (`combFoldProgram`). When the values of the comb have size at most `K (N + 1)^K` for the length `N` of the word, the
program returns the value of the root (`combFoldP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg KeyProg
open CombExt (pfx clsPfx length_pfx)
open scoped BigOperators

namespace CombProg

variable (L : ExactFieldPresentation)

/-- **The cap of the fold of a comb** with `n` entries and values of size at most `K (n + 1)^K`. -/
def combCapPoly (K : ℕ) : Polynomial ℕ :=
  2 * (Polynomial.X * (Polynomial.C K * (Polynomial.X + 1) ^ K + 1) + 1)

/-- The cap polynomial of the comb takes the value `2 (n (K (n + 1)^K + 1) + 1)` at `n`. -/
theorem combCapPoly_eval (K n : ℕ) : (combCapPoly K).eval n = 2 * (n * (K * (n + 1) ^ K + 1) + 1) := by
  simp [combCapPoly]

/-- **The cap from the entries**, in unary. -/
def combCapProgram (K : ℕ) : Program (List (CEntry L)) ℕ (listBitEncoding (CEB L)) unaryNatBitEncoding :=
  (fixedNaturalPolynomialEval (combCapPoly K)).comp (framedListLengthUnary (CEB L))

/-- The cap program of the comb computes the cap. -/
theorem combCapProgram_run (K : ℕ) (es : List (CEntry L)) :
    (combCapProgram L K).run es = 2 * (es.length * (K * (es.length + 1) ^ K + 1) + 1) := by
  simp only [combCapProgram, Program.comp_run, framedListLengthUnary_run, fixedNaturalPolynomialEval_run,
    combCapPoly_eval]

end CombProg

/-- The number of entries of a tree is its number of nodes. -/
theorem JVTreeX.length_entriesX {K E : Type} (x₀ : NodeVal K × E) :
    ∀ t : JVTreeX K E, (t.entries x₀).length = t.size
  | .leaf _ _ => rfl
  | .node _ _ _ _ l r => by
    simp only [JVTreeX.entries, JVTreeX.size, List.length_append, List.length_singleton,
      JVTreeX.length_entriesX x₀ l, JVTreeX.length_entriesX x₀ r]

namespace VerShared

open CombProg
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws) {d : ℕ} {M : ℕ}

/-- The join step of the fold of the comb, on the values and entries of the comb. -/
def combJoinStepProgram : Program (List (CVal L) × CEntry L) (List (CVal L))
    (prodBitEncoding (listBitEncoding (CVB L)) (CEB L)) (listBitEncoding (CVB L)) :=
  joinStepX R.conj (Fintype.card R.Reg) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)

end VerShared

namespace VerificationData

open CombProg
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws) {d : ℕ}
  (xs : (b : Fin V.pieces) → ℕ → V.St laws [b]) (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (i₀ : Fam.ι)

/-- The input of the fold of the comb: the cap from the number of entries, the empty stack, the entries. -/
def combFoldInProgram (K : ℕ) : Program (List (ℕ × ℕ) × List (List (ℕ × ℕ))) ((ℕ × List (CVal L)) × List (CEntry L)) (IB)
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding (listBitEncoding (CVB L))) (CEB L)) :=
  (((combCapProgram L K).fanout (constant (listBitEncoding (CEB L)) (listBitEncoding (CVB L)) [])).fanout
    (Program.identity (listBitEncoding (CEB L)))).comp (V.combEntriesProgram xs Fam eι i₀ (d := d))

/-- The capped fold of the comb on its input: the cap and the stack after the entries. -/
def combFoldCoreProgram (K : ℕ) : Program (List (ℕ × ℕ) × List (List (ℕ × ℕ))) (ℕ × List (CVal L)) (IB)
    (prodBitEncoding unaryNatBitEncoding (listBitEncoding (CVB L))) :=
  (cappedThreadFold (listBitEncoding (CVB L)) (CEB L) (V.combJoinStepProgram (d := d)) []).comp
    (V.combFoldInProgram xs Fam eι i₀ (d := d) K)

/-- **The fold of the comb as a program**: the entries of the comb, the cap from their number, the capped fold, the
stack. -/
def combFoldProgram (K : ℕ) : Program (List (ℕ × ℕ) × List (List (ℕ × ℕ))) (List (CVal L)) (IB) (listBitEncoding (CVB L)) :=
  (projectSecond unaryNatBitEncoding (listBitEncoding (CVB L))).comp (V.combFoldCoreProgram xs Fam eι i₀ (d := d) K)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
