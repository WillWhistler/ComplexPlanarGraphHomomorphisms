module

public import SymPlGH.Evaluation.Odd.Record.CombEntriesProgramAt
public import SymPlGH.Evaluation.Odd.Record.CombFoldProgram

/-!
# The fold of the comb at a member of a family as a program

See Section 14.

The program prints the entries of the comb of the static data `combStaticAt` from the pairs of a word and its labels
(`combEntriesPAt`), computes the cap `2 (n (K (n + 1)^K + 1) + 1)` from the number `n` of entries (`combCapProgram`), and
runs the capped fold of the comb on the entries (`combFoldPAt`). When the values of the comb have size at most
`K (N + 1)^K` for the length `N` of the word, the program returns the value of the root (`combFoldPAt_run`).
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

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseFamily

open CombProg

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (W.map V.base)) (R.Reg × WordIdx R.letterDim (W.map V.base)) L.K)
  {M : ℕ} (eι : F.ι ≃ Fin M) (i₀ : F.ι)

/-- The input of the fold of the comb: the cap from the number of entries, the empty stack, the entries. -/
def combFoldInPAt (K : ℕ) : Program (List (ℕ × ℕ) × List (List (ℕ × ℕ))) ((ℕ × List (CVal L)) × List (CEntry L)) IB
    (TM2ThreadedListFold.inputEncoding (cappedThreadStateEncoding (listBitEncoding (CVB L))) (CEB L)) :=
  (((combCapProgram L K).fanout (constant (listBitEncoding (CEB L)) (listBitEncoding (CVB L)) [])).fanout
    (Program.identity (listBitEncoding (CEB L)))).comp (combEntriesPAt Wa F Xs Pi eι i₀)

/-- The input program of the comb fold at a member computes it. -/
theorem combFoldInPAt_run (K : ℕ) (x : List (ℕ × ℕ) × List (List (ℕ × ℕ))) :
    (combFoldInPAt Wa F Xs Pi eι i₀ K).run x =
      (((combCapProgram L K).run ((combEntriesPAt Wa F Xs Pi eι i₀).run x), []), (combEntriesPAt Wa F Xs Pi eι i₀).run x) :=
  rfl

/-- The capped fold of the comb on its input: the cap and the stack after the entries. -/
def combFoldCorePAt (K : ℕ) : Program (List (ℕ × ℕ) × List (List (ℕ × ℕ))) (ℕ × List (CVal L)) IB
    (prodBitEncoding unaryNatBitEncoding (listBitEncoding (CVB L))) :=
  (cappedThreadFold (listBitEncoding (CVB L)) (CEB L) (V.combJoinStepProgram (d := d)) []).comp
    (combFoldInPAt Wa F Xs Pi eι i₀ K)

/-- The core program of the comb fold at a member computes it. -/
theorem combFoldCorePAt_run (K : ℕ) (x : List (ℕ × ℕ) × List (List (ℕ × ℕ))) :
    (combFoldCorePAt Wa F Xs Pi eι i₀ K).run x =
      (cappedThreadFold (listBitEncoding (CVB L)) (CEB L) (V.combJoinStepProgram (d := d)) []).run
        ((combFoldInPAt Wa F Xs Pi eι i₀ K).run x) :=
  Program.comp_run _ _ _

/-- **The fold of the comb as a program**: the entries of the comb, the cap from their number, the capped fold, the
stack. -/
def combFoldPAt (K : ℕ) : Program (List (ℕ × ℕ) × List (List (ℕ × ℕ))) (List (CVal L)) IB
    (listBitEncoding (CVB L)) :=
  (projectSecond unaryNatBitEncoding (listBitEncoding (CVB L))).comp (combFoldCorePAt Wa F Xs Pi eι i₀ K)

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The program returns the value of the root of the comb** (Section 15), when the values of the comb over the
word of `k + 1` letters have size at most `K (k + 2)^K`. -/
theorem combFoldPAt_run (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) (hlive : F.LivePropagates)
    (hAL : ∀ i, (F.F i).ActionLaws) (code : Cl → ℕ) (hcode : Function.Injective code) (a : ℕ → Fin V.pieces)
    (cl : ℕ → Cl) (k : ℕ) (labs : List (List (ℕ × ℕ)))
    (hl : labs.length ≤ 1) (K : ℕ)
    (hB : ∀ x ∈ (combTreeK (combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl
        (k + 1)).evals R.conj (Fintype.card R.Reg) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces),
      (valXBits (recPres L) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).size x ≤
        K * (k + 2) ^ K) :
    (combFoldPAt Wa F Xs Pi eι i₀ K).run (((List.range (k + 1)).map fun i => ((a i).val, code (cl i))), labs) =
      [(combTreeK (combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl (k + 1)).eval
        R.conj (Fintype.card R.Reg) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)] := by
  have hE := combEntriesAtOf_eq Wa F Xs Pi eι i₀ hA hF hW hC hlive hAL code hcode a cl k labs hl
  have hsize := size_combTreeK (combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl k
  have hB' : ∀ x ∈ (combTreeK (combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl
      (k + 1)).evals R.conj (Fintype.card R.Reg) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces),
      (valXBits (recPres L) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)).size x ≤
        K * ((combTreeK (combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl
          (k + 1)).size + 1) ^ K :=
    fun x hx => (hB x hx).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hrun := treeFoldX_run R.conj (Fintype.card R.Reg)
    (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)
    (combTreeK (combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl (k + 1)) _ hB'
  have hE' := (combEntriesPAt_run Wa F Xs Pi eι i₀
    (((List.range (k + 1)).map fun i => ((a i).val, code (cl i)))) labs).trans hE
  have hlen := JVTreeX.length_entriesX (cdflt (L := L))
    (combTreeK (combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl (k + 1))
  unfold combFoldPAt
  rw [Program.comp_run, projectSecond_run, combFoldCorePAt_run, combFoldInPAt_run, hE', combCapProgram_run, hlen]
  exact congrArg Prod.snd hrun

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
