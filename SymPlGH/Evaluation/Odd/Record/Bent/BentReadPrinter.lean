module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentReadTokens
public import SymPlGH.Evaluation.Odd.Record.Bent.BentTokensPrinter
public import SymPlGH.Evaluation.Odd.Record.CompileBent
public import SymPlGH.Evaluation.Odd.Record.ReadShape

/-!
# The printer of the bent compiled record with readers

Lemma 15.18 (the record is printed in polynomial time),
Lemma 15.18.

The token word of the bent compiled expression with a reader on every letter is the bent printer
with readers (`BentFold.exists_bentReadTokensProgram`) applied to the token word of the compiled
expression (`compiledTokensProgram`): the compiled expression is a tree state as data followed by a
cap system (`ExpansionTable.compiledExpr_eq`), and its bent record with readers is the bent compiled
expression with readers (`ExpansionTable.tokens_bentReadCompiledExpr`). With the value of the record
(`ExpansionTable.sum_bentReadCompiledExpr`) and its flat shape this is the record compilation with its
program (`readRecordCompilationProgram_of_planeTree`); its expression is read at every letter
(`ExpansionTable.readRecordShape_bentReadCompiledExpr`), which gives the `compile` field of the
obligations (`compile_of_planeTree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Geometry
open Bend

variable {L : ExactFieldPresentation} {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ}

/-- **The printer of the bent compiled record with readers**: the bent printer with readers after the
printer of the compiled record. -/
def bentReadPrinterProgram [NeZero period] (ι : D.presentation.field.K →ₐ[ℚ] L.K)
    (R : RecordDatum L) (hdual : ∀ a, R.dual (R.dual a) = a)
    (T : ExpansionTable R (recordPresentation D ι) (recordPalette D period ι) period (RingHom.id L.K))
    (C : PlaneTreeProgram (oddContextBits D period ι) (oddGraph (D := D) (period := period))) :
    Program (OddContext D period ι) (List ExprToken) (oddContextBits D period ι) tokensBits :=
  (BentFold.bentReadTokensProgramOf (R.bendSignature hdual)).comp (compiledTokensProgram T C)

/-- **The printer prints the token word of the bent compiled expression with readers.** -/
theorem bentReadPrinterProgram_run [NeZero period] (ι : D.presentation.field.K →ₐ[ℚ] L.K)
    (R : RecordDatum L) (hdual : ∀ a, R.dual (R.dual a) = a) (root : L.K)
    (T : ExpansionTable R (recordPresentation D ι) (recordPalette D period ι) period (RingHom.id L.K))
    (TL : T.Laws root)
    (C : PlaneTreeProgram (oddContextBits D period ι) (oddGraph (D := D) (period := period)))
    (x : OddContext D period ι) :
    (bentReadPrinterProgram ι R hdual T C).run x =
      (T.bentReadCompiledExpr x.val.val.val.val hdual (C.program.run x)).tokens := by
  change (BentFold.bentReadTokensProgramOf (R.bendSignature hdual)).run
    ((compiledTokensProgram T C).run x) = _
  rw [compiledTokensProgram_run T TL C x]
  rw [T.compiledExpr_eq]
  unfold ExpansionTable.bentReadCompiledExpr
  cases h : T.capSysOf x.val.val.val.val (C.program.run x) with
  | some c => exact BentFold.bentReadTokensProgramOf_run _ _ c (T.isCapSystem_capSys _ _ c h)
  | none => exact BentFold.bentReadTokensProgramOf_run _ _ _ T.isCapSystem_closerCap

/-- The record compilation with readers over `R.bendDatum hdual`: the bent compiled expression with a
reader on every letter, with the value of the compiled expression. -/
def readRecordCompilationOfPlaneTree [NeZero period] (ι : D.presentation.field.K →ₐ[ℚ] L.K)
    (R : RecordDatum L) (laws : R.Laws) (hS : R.Snake) (hdual : ∀ a, R.dual (R.dual a) = a)
    (root : L.K)
    (T : ExpansionTable R (recordPresentation D ι) (recordPalette D period ι) period (RingHom.id L.K))
    (TL : T.Laws root)
    (C : PlaneTreeProgram (oddContextBits D period ι) (oddGraph (D := D) (period := period))) :
    RecordCompilation (period := period) ι (R.bendDatum hdual) root where
  expr x := T.bentReadCompiledExpr x.val.val.val.val hdual (C.program.run x)
  value_eq x := by
    rw [(bentRecordCompilationOfPlaneTree ι R laws hS hdual root T TL C).value_eq x]
    congr 1
    show Expr.value _ _ (T.bentCompiledExpr x.val.val.val.val hdual (C.program.run x)) () () =
      Expr.value _ _ (T.bentReadCompiledExpr x.val.val.val.val hdual (C.program.run x)) () ()
    unfold ExpansionTable.bentCompiledExpr ExpansionTable.bentReadCompiledExpr
    rcases T.capSysOf x.val.val.val.val (C.program.run x) with _ | c <;> dsimp only <;>
      exact congrFun (congrFun (Bend.value_bentReadRecord (R.bendSignature hdual) (R.bendDatum hdual).letterDim
        (R.bendDatum hdual).signatureMat _ _).symm ()) ()

/-- **The record compilation with readers and its program** (Section 15). -/
def readRecordCompilationProgram_of_planeTree [NeZero period] (ι : D.presentation.field.K →ₐ[ℚ] L.K)
    (R : RecordDatum L) (laws : R.Laws) (hS : R.Snake) (hdual : ∀ a, R.dual (R.dual a) = a)
    (root : L.K)
    (T : ExpansionTable R (recordPresentation D ι) (recordPalette D period ι) period (RingHom.id L.K))
    (TL : T.Laws root)
    (C : PlaneTreeProgram (oddContextBits D period ι) (oddGraph (D := D) (period := period))) :
    RecordCompilationProgram (period := period) ι (R.bendDatum hdual) root where
  toRecordCompilation := readRecordCompilationOfPlaneTree ι R laws hS hdual root T TL C
  exprProgram := bentReadPrinterProgram ι R hdual T C
  exprProgram_eq := bentReadPrinterProgram_run ι R hdual root T TL C
  shape x := T.flatRecordShape_bentReadCompiledExpr x.val.val.val.val hdual (C.program.run x)

/-- **The bent compiled expression with readers is read at every letter** (Section 15). -/
theorem ExpansionTable.readRecordShape_bentReadCompiledExpr {R : RecordDatum L} {q' : ℕ}
    {Pr : Presentation q' q'} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N] {embed : Pr.field.K →+* L.K}
    (T : ExpansionTable R Pr Res N embed) (x : FieldedInput Pr) (hdual : ∀ a, R.dual (R.dual a) = a)
    (code : PlaneTreeCode) :
    ReadRecordShape (T.bentReadCompiledExpr x hdual code) := by
  unfold ExpansionTable.bentReadCompiledExpr
  split
  · next c hc =>
    exact ⟨_, _, _, rfl, (bendShape _ _ c (T.isCapSystem_capSys _ _ c hc)).1,
      (bendShape _ _ c (T.isCapSystem_capSys _ _ c hc)).2⟩
  · exact ⟨_, _, _, rfl, (bendShape _ _ _ T.isCapSystem_closerCap).1, (bendShape _ _ _ T.isCapSystem_closerCap).2⟩

/-- **The record compilation read at every letter with its program** (Section 15). -/
def readCompilationProgram_of_planeTree [NeZero period] (ι : D.presentation.field.K →ₐ[ℚ] L.K)
    (R : RecordDatum L) (laws : R.Laws) (hS : R.Snake) (hdual : ∀ a, R.dual (R.dual a) = a)
    (root : L.K)
    (T : ExpansionTable R (recordPresentation D ι) (recordPalette D period ι) period (RingHom.id L.K))
    (TL : T.Laws root)
    (C : PlaneTreeProgram (oddContextBits D period ι) (oddGraph (D := D) (period := period))) :
    ReadRecordCompilationProgram (period := period) ι (R.bendDatum hdual) root where
  toRecordCompilationProgram := readRecordCompilationProgram_of_planeTree ι R laws hS hdual root T TL C
  readShape x := T.readRecordShape_bentReadCompiledExpr x.val.val.val.val hdual (C.program.run x)

/-- **The record compilation from an expansion table** (Section 15): the bent record compilation with a
reader on every letter and its program, along every plane tree program. -/
theorem compile_of_table [NeZero period] (ι : D.presentation.field.K →ₐ[ℚ] L.K) (R : RecordDatum L)
    (laws : R.Laws) (hS : R.Snake) (hdual : ∀ a, R.dual (R.dual a) = a) (root : L.K)
    (T : ExpansionTable R (recordPresentation D ι) (recordPalette D period ι) period (RingHom.id L.K))
    (TL : T.Laws root) :
    PlaneTreeProgram (oddContextBits D period ι) (oddGraph (D := D) (period := period)) →
      Nonempty (ReadRecordCompilationProgram (period := period) ι (R.bendDatum hdual) root) := fun C =>
  ⟨readCompilationProgram_of_planeTree ι R laws hS hdual root T TL C⟩

end SymPlGH.Evaluation.Odd.Record
