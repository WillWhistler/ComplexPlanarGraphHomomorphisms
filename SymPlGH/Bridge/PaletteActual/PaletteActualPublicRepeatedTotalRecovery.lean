module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalQuery
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Costed total public CSP answer recovery

Zero-variable inputs use the exact fixed-field nullary product and
ignore the oracle transcript. Positive-width inputs use the proved
one-query scalar-and-circle correction on the original checked code.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 4096

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The program recovering the answer of any public CSP instance from its queries. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedTotalRecoveryProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (CheckedRawCSP L × List P.K) P.K
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) := by
  let I := checkedRawCSPBitEncoding L
  let A := listBitEncoding (valueBitEncoding P)
  let Pair := prodBitEncoding I A
  let source := projectFirst I A
  let answers := projectSecond I A
  let raw := Program.eraseSubtype RawInstance.complexityBitEncoding
    (fun code => code.WellFormed L.toIndexedArityFamily)
  let zero := (publicCSPZeroGlobalValueProgram P L).comp
    (raw.comp source)
  let positive := (R.publicRepeatedAnswerListRecoveryProgram P
    signatureEncoding).comp
      ((publicCSPPositiveSanitizerProgram L).comp source |>.fanout answers)
  let test := (publicCSPZeroGlobalTestProgram L).comp source
  exact (selectByBool (valueBitEncoding P)).comp
    (test.fanout (zero.fanout positive))

/-- The total recovery program recovers the value from the answers. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedTotalRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : CheckedRawCSP L) (answers : List P.K) :
    (R.publicRepeatedTotalRecoveryProgram P signatureEncoding).run
      (source, answers) =
    if source.val.variableCount = 0 then
      (publicCSPZeroGlobalValueProgram P L).run source.val
    else
      (R.publicRepeatedAnswerListRecoveryProgram P
        signatureEncoding).run
        ((publicCSPPositiveSanitizerProgram L).run source, answers) := by
  change (selectByBool (valueBitEncoding P)).run
    ((publicCSPZeroGlobalTestProgram L).run source,
      ((publicCSPZeroGlobalValueProgram P L).run source.val,
        (R.publicRepeatedAnswerListRecoveryProgram P
          signatureEncoding).run
          ((publicCSPPositiveSanitizerProgram L).run source, answers))) = _
  rw [publicCSPZeroGlobalTestProgram_run, selectByBool_run]
  simp only [decide_eq_true_eq]

end SymPlGH.Bridge
