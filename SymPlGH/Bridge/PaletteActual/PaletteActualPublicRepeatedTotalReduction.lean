module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalRecovery
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPositiveReductionExact
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Full checked CSP to official planar Holant reduction

Every well-formed fixed-language weighted-CSP code is covered,
including repeated scopes, nullary factors, no factors, isolated
variables, zero global width, and an empty domain. Positive width
uses one source-paid actual fixed-palette planar query. Zero width
uses the exact nullary evaluator and makes no oracle query.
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
open SymPlGH.Reduction.Exact

theorem weightedPartition_congr
    {K : Type} [CommSemiring K] {d : ℕ}
    (L : WeightedLanguage K d)
    (first second : RawInstance)
    (hcode : first = second)
    (hfirst : first.WellFormed L.toIndexedArityFamily)
    (hsecond : second.WellFormed L.toIndexedArityFamily) :
    (first.denoteWeighted L hfirst).partitionFunction =
      (second.denoteWeighted L hsecond).partitionFunction := by
  cases hcode
  rfl

/-- A standard-TM2 reduction from every checked raw weighted-CSP
code over the fixed language to official planar Holant of the fixed
physical palette. The query transcript has length zero or one. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedTotalStructuredFiniteQuery
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    StructuredFiniteQuery
      (checkedRawCSPBitEncoding L)
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (checkedRawCSPPartition L)
      (planarHolantTarget P) where
  queries source :=
    (R.publicRepeatedTotalQueryListProgram P signatureEncoding).run source
  recover source answers :=
    (R.publicRepeatedTotalRecoveryProgram P signatureEncoding).run
      (source, answers)
  correct source := by
    rw [R.publicRepeatedTotalRecoveryProgram_run,
      R.publicRepeatedTotalQueryListProgram_run]
    by_cases hzero : source.val.variableCount = 0
    · simp only [ite_eq_left hzero, List.map_nil]
      exact publicCSPZeroGlobalValueProgram_correct P L
        source.val hzero source.property
    · simp only [ite_eq_right hzero]
      let positive := (publicCSPPositiveSanitizerProgram L).run source
      have hsource : positive.val = source.val := by
        simp only [positive,
          publicCSPPositiveSanitizerProgram_run_val,
          ite_eq_right hzero]
      have hpositive :
          (R.publicRepeatedAnswerListRecoveryProgram P
            signatureEncoding).run
            (positive,
              ((R.publicRepeatedQueryListProgram P
                signatureEncoding).run positive).map
                  (planarHolantTarget P)) =
            (positive.val.denoteWeighted L
              positive.property.2).partitionFunction :=
        R.publicRepeatedPositiveReduction_exact P signatureEncoding positive
      exact hpositive.trans (by
        exact weightedPartition_congr L positive.val source.val
          hsource positive.property.2 source.property)
  queryProgram := R.publicRepeatedTotalQueryListProgram P signatureEncoding
  recoveryProgram := R.publicRepeatedTotalRecoveryProgram P signatureEncoding
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

end SymPlGH.Bridge
