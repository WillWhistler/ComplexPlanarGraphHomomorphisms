module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseUnaryRowProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseEventChecked
public import SymPlGH.Core.Boolean.BooleanModFourSelectedPortExpansion

/-!
# Mod-four value of the physical affine unary event scan

The source-paid variable-phase program adds each matching unary
coefficient and twice each matching strict local polar bit. This
identity is independent of source well-formedness and is used to
compare the physical row with the canonical quadratic phase.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Complexity.Structured

private theorem sum_flatten_map {A M : Type*} [AddCommMonoid M]
    (rows : List (List A)) (f : A → M) :
    ((rows.flatten).map f).sum =
      (rows.map fun row => (row.map f).sum).sum := by
  induction rows with
  | nil => simp
  | cons row rest _ => simp [List.sum_append, Function.comp_def]

/-- Exact mod-four expansion of one variable's printed phase tag. -/
theorem fixedAffineVariablePhaseProgram_cast
    (unaryEvents : List (ℕ × Fin 4))
    (pairEvents : List IndexedBooleanPairRow)
    (vertex : ℕ) :
    ((fixedAffineVariablePhaseProgram.run
      ((unaryEvents, pairEvents), vertex)).val : ZMod 4) =
      (unaryEvents.map fun event =>
        if event.1 = vertex then (event.2.val : ZMod 4) else 0).sum +
      (pairEvents.map fun event =>
        if decide (event.1.1 = vertex) &&
            decide (event.1.2 = vertex) && event.2 then
          (2 : ZMod 4) else 0).sum := by
  rw [fixedAffineVariablePhaseProgram_run,
    booleanPhaseTable_cast]
  simp [List.map_map, Function.comp_def]

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)

/-- The physical unary event sum equals the canonical finite sum
of selected local coordinate phases. -/
theorem fixedAffinePrintedUnarySum_checked
    (vertex : Fin code.variableCount) :
    (((fixedAffineAllUnaryEventsProgram P language tables).run code).map
      fun event =>
        if event.1 = vertex.val then
          (event.2.val : ZMod 4) else 0).sum =
      ∑ constraint : Fin code.constraints.length,
        ∑ port : Fin (language.arity
            (code.labelAt hwell constraint)),
          if code.variableAt hwell constraint port = vertex then
            tables.phase (code.labelAt hwell constraint)
              (affineCanonicalBasis
                (language.arity (code.labelAt hwell constraint)) port)
          else 0 := by
  rw [fixedAffineAllUnaryEventsProgram_checked
    P language tables code hwell, sum_flatten_map]
  simp only [List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro constraint _
  simp only [Function.comp_def]
  rw [List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro port _
  simp [Fin.ext_iff, phaseFin4_cast]

end SymPlGH.Bridge
