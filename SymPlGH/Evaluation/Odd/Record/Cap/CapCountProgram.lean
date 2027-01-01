module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapKeepProgram
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# The program of the cap count of a compilation (Section 15)

Lemma 15.23 (the arcs are capped one at a time, so the number of steps is the number of
arcs, which is polynomial).

The token word of a record expression `m ; c` with a cap system `c` ends with one composition token per cap and the
final one, after the final identity of the cap system (`RecordDatum.tokens_capSystem`); the program
`capStepsTokProgram` reads the number of caps from it. The first that many tokens, each replaced by a unit, are a unit
list of the length of the cap count, read from the token word of the compiled expression (`capCountProgram`,
`capCountProgram_length`). With a frame of the support before the first cap this gives the programs of the cap order
(`capOrderPrograms_of_start`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record
open RecordDatum

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **A record expression has at least as many tokens as caps.** -/
theorem capCount_le_length_tokens {w : List (Fin R.letters)} (m : Expr R.signature [] w) {c : Expr R.signature w []}
    (hc : IsCapSystem c) : R.capCount c ≤ (Expr.comp m c).tokens.length := by
  obtain ⟨pre, hpre⟩ := R.tokens_capSystem hc
  have e : (Expr.comp m c).tokens = m.tokens ++ c.tokens ++ [(3, [])] := rfl
  rw [e, hpre]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

end RecordDatum

/-- The program replacing every token by a unit. -/
def unitOfTokenProgram : Program ExprToken Unit (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
    unitBitEncoding :=
  constant (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) unitBitEncoding ()

/-- **The unit list of the cap count of a token word**: the first tokens, as many as caps, each replaced by a unit. -/
def capUnitsTokProgram : Program (List ExprToken) (List Unit) tokensBits (listBitEncoding unitBitEncoding) :=
  (mapFramedList unitOfTokenProgram).comp
    ((takeFramedList (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))).comp
      (capStepsTokProgram.fanout (Program.identity tokensBits)))

/-- The program of the cap units returns one unit for each cap step. -/
theorem capUnitsTokProgram_run (toks : List ExprToken) :
    capUnitsTokProgram.run toks = (toks.take (capStepsTokProgram.run toks)).map fun _ => () := by
  simp only [capUnitsTokProgram, Program.comp_run, mapFramedList_run, unitOfTokenProgram]
  rfl

variable {q : ℕ} {P₀ : Presentation q q} {Rp : ResiduePalette P₀} {D : FramedProductData P₀ Rp} {period : ℕ}
  {L : ExactFieldPresentation} {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R : RecordDatum L} {root : L.K}

/-- **The program of the cap count of a compilation**: the unit list of the cap count read from the token word of the
compiled expression. -/
def capCountProgram (C : ReadRecordCompilationProgram (period := period) ι R root) :
    Program (OddContext D period ι) (List Unit) (oddContextBits D period ι) (listBitEncoding unitBitEncoding) :=
  capUnitsTokProgram.comp C.exprProgram

/-- **The cap count program has the length of the number of caps** (Section 15). -/
theorem capCountProgram_length (C : ReadRecordCompilationProgram (period := period) ι R root) (x) :
    ((capCountProgram C).run x).length = R.capSteps (C.expr x) := by
  obtain ⟨w, t, c, he, -, hc⟩ := C.readShape x
  have hrun : (capCountProgram C).run x = capUnitsTokProgram.run (C.expr x).tokens := by
    show capUnitsTokProgram.run (C.exprProgram.run x) = _
    rw [C.exprProgram_eq]
  rw [hrun, capUnitsTokProgram_run, he, capStepsTokProgram_run R _ hc, List.length_map, List.length_take,
    Nat.min_eq_left (R.capCount_le_length_tokens _ hc)]
  show R.capCount c = R.capCount (Expr.comp (Bend.readAll t) c) - 1
  simp [capCount]

section Programs

variable {p : ℕ} {P : Presentation p p} {Rp' : ResiduePalette P} {D' : FramedProductData P Rp'} {period' : ℕ}

/-- **The programs of the cap order from a frame of the support before the first cap** (Section 15): the cap count of
`capCountProgram` and a program printing a frame of the support of the tree. -/
theorem capOrderPrograms_of_start (I : OddRecordInputs D' period')
    (C : ReadRecordCompilationProgram (period := period') I.ι I.datum I.root)
    (hcaps : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse (I.datum.NaturalCoupon I.laws) c)
    {q' : ℕ} (CL : RecordCodeLegs I.datum I.laws q')
    (start : Program (OddContext D' period' I.ι) (RecordFrameCode q') (oddContextBits D' period' I.ι)
      (recordFrameCodeBits q'))
    (hstart : ∀ x, RecordFrameFor
      (I.datum.capRuleL I.code I.hr CL (C.readShape x) (capsNaturalE_of_capsUse I (hcaps x))).tree (start.run x)) :
    CapOrderPrograms I C hcaps CL :=
  ⟨⟨capCountProgram C, capCountProgram_length C⟩, ⟨start, hstart⟩⟩

end Programs

end SymPlGH.Evaluation.Odd.Record
