module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositiveSanitizer
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Costed total public CSP query selector

The zero-variable branch emits an empty official query transcript.
Otherwise, the original checked raw code is retyped to the
positive-width source and the exact physical one-query compiler runs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The program printing the query list of any public CSP instance. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedTotalQueryListProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (CheckedRawCSP L) (List (PlaneInput P))
      (checkedRawCSPBitEncoding L)
      (listBitEncoding (planeInputBitEncoding P)) := by
  let I := checkedRawCSPBitEncoding L
  let Q := listBitEncoding (planeInputBitEncoding P)
  let zero := constant I Q []
  let positive := (R.publicRepeatedQueryListProgram P
    signatureEncoding).comp (publicCSPPositiveSanitizerProgram L)
  exact (selectByBool Q).comp
    ((publicCSPZeroGlobalTestProgram L).fanout
      (zero.fanout positive))

/-- The total query list program writes the queries of a repeated instance. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedTotalQueryListProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : CheckedRawCSP L) :
    (R.publicRepeatedTotalQueryListProgram P signatureEncoding).run source =
      if source.val.variableCount = 0 then [] else
        (R.publicRepeatedQueryListProgram P signatureEncoding).run
          ((publicCSPPositiveSanitizerProgram L).run source) := by
  change (selectByBool
      (listBitEncoding (planeInputBitEncoding P))).run
    ((publicCSPZeroGlobalTestProgram L).run source,
      ([], (R.publicRepeatedQueryListProgram P signatureEncoding).run
        ((publicCSPPositiveSanitizerProgram L).run source))) = _
  rw [publicCSPZeroGlobalTestProgram_run, selectByBool_run]
  simp only [decide_eq_true_eq]

end SymPlGH.Bridge
