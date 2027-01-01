module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputsProg

/-!
# The printer of an expression with its decorated program and the input references (Section 14.10, Lemma 14.37)

From a program printing an expression with its decorated program `P`, the program printing the expression with the
decorated program followed by the input nodes of its transports (`withInputsP`, `withInputsP_run`), and the programs of
the input table and of its member values on the input with a tuple (`inputsInsP`, `inputsInsP_run`, `inputsIvP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB eraseProgram eraseProgram_run)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (tokensP tokensP_run decoSelBits permsBits)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} {Ctx : Type} {cb : BitEncoding Ctx}
  (edP : Program Ctx (CExpr R₀.signature × DecoProgram) cb (prodBitEncoding compressBits decoProgramBits))
  (trL : ℕ) (lab0P labYP : Program (EX Ctx) (ℕ × ℕ) (EXB cb) LabB)

/-- The tokens of the printed expression. -/
abbrev edToksP : Program Ctx (List CToken) cb (listBitEncoding ctokenBits) :=
  (tokensP (R := R₀)).comp ((projectFirst _ _).comp edP)

/-- The erased printed decorated program. -/
abbrev edWsP : Program Ctx WordProgram cb (listBitEncoding wordNodeBits) :=
  eraseProgram.comp ((projectSecond _ _).comp edP)

/-- The length of the printed decorated program. -/
abbrev edLenP : Program Ctx ℕ cb NB := lengthProgram ((projectSecond _ _).comp edP)

/-- **The printer with the input references**: the printed expression with its decorated program followed by the
input nodes of its transports. -/
def withInputsP : Program Ctx (CExpr R₀.signature × DecoProgram) cb (prodBitEncoding compressBits decoProgramBits) :=
  ((projectFirst _ _).comp edP).fanout (EvenProg.appP ((projectSecond _ _).comp edP)
    (inSuffixP (edToksP edP) (edWsP edP) (edLenP edP) trL lab0P labYP))

theorem withInputsP_run (lab : ℕ → ℕ → ℕ → ℕ × ℕ) (x : Ctx)
    (h0 : ∀ e ∈ wordNodesFrom (edP.run x).1 0 0, lab0P.run ((e.1, e.2.1, nodeTok e.2.2), x) = lab e.1 e.2.1 0)
    (hY : ∀ e ∈ wordNodesFrom (edP.run x).1 0 0, ∀ a b,
      (eraseDecorated (edP.run x).2).getD (nodeTok e.2.2).2.2.1.1 .empty = .cat a b →
        labYP.run ((e.1, e.2.1, nodeTok e.2.2), x) = lab e.1 e.2.1 ((eraseDecorated (edP.run x).2).word a).length) :
    (withInputsP edP trL lab0P labYP).run x = ((edP.run x).1, (edP.run x).2 ++
      inSuffix (eraseDecorated (edP.run x).2) trL (edP.run x).2.length lab (edP.run x).1) := by
  simp only [withInputsP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run,
    EvenProg.appP_run]
  rw [inSuffixP_run (edToksP edP) (edWsP edP) (edLenP edP) trL lab0P labYP lab (edP.run x).1 x
    (by simp [tokensP_run]) (by simpa [eraseProgram_run] using h0) (by simpa [eraseProgram_run] using hY)]
  simp [eraseProgram_run, lengthProgram_run]

variable {d : ℕ}

/-- **The input table on the input with a tuple**: the input table of the printed expression after its decorated
program. -/
def inputsInsP : Program (Ctx × List (Fin d)) (List (ℕ × DecoSel R₀ ℕ))
    (prodBitEncoding cb (listBitEncoding (finBitEncoding d)))
    (listBitEncoding (prodBitEncoding NB (decoSelBits (R := R₀) NB))) :=
  (inTurnsP (edToksP edP) (edWsP edP) (edLenP edP) trL).comp (projectFirst _ _)

theorem inputsInsP_run (z : Ctx × List (Fin d)) :
    (inputsInsP edP trL (d := d)).run z =
      inTurns (eraseDecorated (edP.run z.1).2) trL (edP.run z.1).2.length (edP.run z.1).1 := by
  simp only [inputsInsP, Program.comp_run, projectFirst_run]
  rw [inTurnsP_run (edToksP edP) (edWsP edP) (edLenP edP) trL (edP.run z.1).1 z.1 (by simp [tokensP_run])]
  simp [eraseProgram_run, lengthProgram_run]

/-- **The member values of the input table**: none listed, so every member reads the value `1`. -/
def inputsIvP {RT : RecordDatum L} : Program (Ctx × List (Fin d)) (List RT.Perms)
    (prodBitEncoding cb (listBitEncoding (finBitEncoding d))) (listBitEncoding (permsBits (R := RT))) :=
  constant _ _ []

theorem inputsIvP_getD {RT : RecordDatum L} (z : Ctx × List (Fin d)) (k : ℕ) :
    ((inputsIvP (RT := RT) (cb := cb)).run z).getD k 1 = 1 := by
  simp [inputsIvP, constant_run]

end SymPlGH.Paper.Section14Record
