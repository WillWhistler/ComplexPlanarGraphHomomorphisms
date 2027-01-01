module

public import SymPlGH.Evaluation.Odd.Record.TokenPrinter
public import SymPlGH.Evaluation.Odd.Record.CompileRecord
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedBranchMachine
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedRecordProgram

/-!
# The input data of the record compilation program

See Section 15. The program reading the edges and the two mark rows of an input
(`inputDataProgram`), from which, with a plane tree code, the token printer prints the token word
of the compiled expression; the marks it reads are those of the expansion table
(`marksNat_eq_rowMarks`); `compiledTokensProgram_run`: on every input the printed word is the
token word of the compiled expression.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Geometry

abbrev U_compileProgram := SymPlGH.unaryNatBitEncoding
abbrev N_compileProgram := SymPlGH.natBitEncoding
abbrev NN_compileProgram := SymPlGH.prodBitEncoding N_compileProgram N_compileProgram
abbrev LNN_compileProgram := SymPlGH.listBitEncoding NN_compileProgram
abbrev CompileProgram.ROWS := SymPlGH.listBitEncoding (SymPlGH.listBitEncoding N_compileProgram)
open CompileProgram

/-- The edges of a numeric graph code. -/
def graphEdgesProgram : Program GraphCode (List (ℕ × ℕ)) graphNumericEncoding LNN_compileProgram where
  run := GraphCode.edges
  outputSize := by
    apply SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.leftVertices, (graph.rightVertices, graph.edges)))
      (function := GraphCode.edges)
      (raw := (((projectSecond U_compileProgram LNN_compileProgram).comp
        (projectSecond U_compileProgram (SymPlGH.prodBitEncoding U_compileProgram LNN_compileProgram))).outputSize))
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.leftVertices, (graph.rightVertices, graph.edges)))
      (function := GraphCode.edges)
      (raw := (((projectSecond U_compileProgram LNN_compileProgram).comp
        (projectSecond U_compileProgram (SymPlGH.prodBitEncoding U_compileProgram LNN_compileProgram))).polytime))
    · intro _; rfl
    · intro _; rfl

/-- The edges and the two mark rows of a fielded input. -/
def inputDataProgram {l r : ℕ} (P : Presentation l r) :
    Program (FieldedInput P) (List (ℕ × ℕ) × (List (List ℕ) × List (List ℕ)))
      (fieldedInputBits P) (SymPlGH.prodBitEncoding LNN_compileProgram (SymPlGH.prodBitEncoding ROWS ROWS)) :=
  ((graphEdgesProgram.comp (PlaneInput.publicToNumericProgram.comp (fieldedGraphProgram P))).fanout
    ((projectSecond (SymPlGH.Bridge.bitizedEncoding encodePlaneInput encodePlaneInput_injective)
      (SymPlGH.prodBitEncoding ROWS ROWS)).comp (fieldedCanonicalRecordProgram P))).transport
    (fun x => (x.graph.val.edges, (List.ofFn fun v => (x.leftMarks v).map Fin.val,
      List.ofFn fun v => (x.rightMarks v).map Fin.val))) (by
      intro x
      simp only [Program.comp_run, Program.fanout_run, projectSecond_run]
      rw [fieldedCanonicalRecordProgram_run]
      show (((fieldedGraphProgram P).run x).val.edges, x.publicRecord.2) = _
      rw [fieldedGraphProgram_run]
      rfl)

/-- The numeric marks are the row marks. -/
theorem marksNat_eq_rowMarks {l : ℕ} {P : Presentation l l} (x : FieldedInput P) (v : VertexCode) :
    ExpansionTable.marksNat x v = TokenTable.rowMarks (List.ofFn fun v => (x.leftMarks v).map Fin.val)
      (List.ofFn fun v => (x.rightMarks v).map Fin.val) v := by
  obtain ⟨s, i⟩ := v
  cases s
  · by_cases h : i < x.graph.val.leftVertices
    · simp [ExpansionTable.marksNat, ExpansionTable.marksAt, TokenTable.rowMarks, h]
      rfl
    · simp [ExpansionTable.marksNat, ExpansionTable.marksAt, TokenTable.rowMarks, h]
  · by_cases h : i < x.graph.val.rightVertices
    · simp [ExpansionTable.marksNat, ExpansionTable.marksAt, TokenTable.rowMarks, h]
      rfl
    · simp [ExpansionTable.marksNat, ExpansionTable.marksAt, TokenTable.rowMarks, h]

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} {L : ExactFieldPresentation}

/-- **The token printer of the compiled expression** along a plane tree program: read the edges
and the two mark rows of the input, print the plane tree code and run the token printer. -/
def compiledTokensProgram [NeZero period] {ι : D.presentation.field.K →ₐ[ℚ] L.K} {R : RecordDatum L}
    (T : ExpansionTable R (recordPresentation D ι) (recordPalette D period ι) period (RingHom.id L.K))
    (C : PlaneTreeProgram (oddContextBits D period ι) (oddGraph (D := D) (period := period))) :
    Program (OddContext D period ι) (List ExprToken) (oddContextBits D period ι) tokensBits :=
  T.tokenTable.printerProgram.comp
    ((inputDataProgram _).restrictInput.restrictInput.restrictInput.restrictInput.fanout C.program)

/-- **The token printer prints the token word of the compiled expression** on every input. -/
theorem compiledTokensProgram_run [NeZero period] {ι : D.presentation.field.K →ₐ[ℚ] L.K}
    {R : RecordDatum L} {root : L.K}
    (T : ExpansionTable R (recordPresentation D ι) (recordPalette D period ι) period (RingHom.id L.K))
    (TL : T.Laws root)
    (C : PlaneTreeProgram (oddContextBits D period ι) (oddGraph (D := D) (period := period)))
    (x : OddContext D period ι) :
    (compiledTokensProgram T C).run x = (T.compiledExpr x.val.val.val.val (C.program.run x)).tokens := by
  change T.tokenTable.printedTokens x.val.val.val.val.graph.val.edges
    (List.ofFn fun v => (x.val.val.val.val.leftMarks v).map Fin.val)
    (List.ofFn fun v => (x.val.val.val.val.rightMarks v).map Fin.val) (C.program.run x) = _
  have := neZero_of_oddContext x
  have hm := marksNat_eq_rowMarks x.val.val.val.val
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp (C.correct x).replays
  have ht := T.treeMicro_eq TL x.val.val.val.val x.val.val.val.property _ _ hm
    (C.program.run x) (C.correct x) st hst
  have h := T.tokenTable.printer_eq x.val.val.val.val _ _ (ExpansionTable.marksNat x.val.val.val.val)
    (C.program.run x) (C.correct x) ht.1 (fun st' hst' => by
      rw [hst] at hst'
      cases hst'
      exact ht.2)
  exact h.trans (T.tokens_compiledExpr x.val.val.val.val (C.program.run x)).symm

end SymPlGH.Evaluation.Odd.Record
