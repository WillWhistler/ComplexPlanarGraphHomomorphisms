module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhasePacketProgram
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Checked physical affine coefficient events

On a checked numeric CSP, physical language labels and scope ports
identify the corresponding fixed local affine tables. These lemmas
align the costed event printers with the canonical finite source
indices; they retain repeated ports as distinct list positions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)

/-- One physical constraint's unary event row is the exact list of
fixed local coordinate phases, with checked source variable IDs. -/
theorem fixedAffineConstraintUnaryEventsProgram_checked
    (constraint : Fin code.constraints.length) :
    (fixedAffineConstraintUnaryEventsProgram P language tables).run
      (code.constraintAt constraint) =
      List.ofFn fun port : Fin (language.arity
          (code.labelAt hwell constraint)) =>
        ((code.variableAt hwell constraint port).val,
          phaseFin4
            (tables.phase (code.labelAt hwell constraint)
              (affineCanonicalBasis
                (language.arity (code.labelAt hwell constraint)) port))) := by
  rw [fixedAffineConstraintUnaryEventsProgram_run,
    code.constraintAt_scope_eq_ofFn_variableAt hwell constraint,
    List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn, List.get_ofFn]
  congr 1
  funext port
  exact congrArg (fun phase =>
    ((code.variableAt hwell constraint port).val, phase))
    (fixedAffineUnaryPhaseLookupProgram_valid P language tables
      (code.labelAt hwell constraint) port)

/-- All unary events in canonical constraint/port order. -/
theorem fixedAffineAllUnaryEventsProgram_checked :
    (fixedAffineAllUnaryEventsProgram P language tables).run code =
      (List.ofFn fun constraint : Fin code.constraints.length =>
        List.ofFn fun port : Fin (language.arity
            (code.labelAt hwell constraint)) =>
          ((code.variableAt hwell constraint port).val,
            phaseFin4
              (tables.phase (code.labelAt hwell constraint)
                (affineCanonicalBasis
                  (language.arity (code.labelAt hwell constraint)) port)))).flatten := by
  change (code.constraints.map
    (fixedAffineConstraintUnaryEventsProgram P language tables).run).flatten = _
  conv_lhs => rw [code.constraints_eq_ofFn_constraintAt]
  rw [List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext constraint
  exact fixedAffineConstraintUnaryEventsProgram_checked
    P language tables code hwell constraint

/-- Every ordered pair of a checked physical constraint's ports
prints the corresponding fixed local polar coefficient. -/
theorem fixedAffineConstraintPolarEventsProgram_checked
    (constraint : Fin code.constraints.length) :
    (fixedAffineConstraintPolarEventsProgram P language tables).run
      (code.constraintAt constraint) =
      (List.ofFn fun first : Fin (language.arity
          (code.labelAt hwell constraint)) =>
        List.ofFn fun second : Fin (language.arity
            (code.labelAt hwell constraint)) =>
          (((code.variableAt hwell constraint first).val,
            (code.variableAt hwell constraint second).val),
           boolOfF2
             (tables.polar (code.labelAt hwell constraint)
               (affineCanonicalBasis
                 (language.arity (code.labelAt hwell constraint)) first)
               (affineCanonicalBasis
                 (language.arity (code.labelAt hwell constraint)) second)))).flatten := by
  rw [fixedAffineConstraintPolarEventsProgram_run,
    code.constraintAt_scope_eq_ofFn_variableAt hwell constraint]
  simp only [List.mapIdx_eq_ofFn, List.length_ofFn,
    List.get_ofFn, List.flatMap_def, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext first
  apply congrArg List.ofFn
  funext second
  exact congrArg (fun bit =>
    (((code.variableAt hwell constraint first).val,
      (code.variableAt hwell constraint second).val), bit))
    (fixedAffinePolarLookupProgram_valid P language tables
      (code.labelAt hwell constraint) first second)

/-- All ordered polar events in canonical constraint and port-pair
order, including diagonal pairs. -/
theorem fixedAffineAllPolarEventsProgram_checked :
    (fixedAffineAllPolarEventsProgram P language tables).run code =
      (List.ofFn fun constraint : Fin code.constraints.length =>
        (List.ofFn fun first : Fin (language.arity
            (code.labelAt hwell constraint)) =>
          List.ofFn fun second : Fin (language.arity
              (code.labelAt hwell constraint)) =>
            (((code.variableAt hwell constraint first).val,
              (code.variableAt hwell constraint second).val),
             boolOfF2
               (tables.polar (code.labelAt hwell constraint)
                 (affineCanonicalBasis
                   (language.arity (code.labelAt hwell constraint)) first)
                 (affineCanonicalBasis
                   (language.arity (code.labelAt hwell constraint)) second)))).flatten).flatten := by
  change (code.constraints.map
    (fixedAffineConstraintPolarEventsProgram P language tables).run).flatten = _
  conv_lhs => rw [code.constraints_eq_ofFn_constraintAt]
  rw [List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext constraint
  exact fixedAffineConstraintPolarEventsProgram_checked
    P language tables code hwell constraint

end SymPlGH.Bridge
