module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseFixedLookup
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# Physical affine-phase occurrence events

Each constraint's scope is enumerated directly from its physical
frames. The unary event row records the phase of each local basis
port. The polar event row records every ordered port pair, including
diagonal pairs. Numeric variable IDs are retained in both rows;
later aggregation accounts for repeated variables without assuming
that a scope is injective.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)

abbrev N_booleanCSPAffinePhaseOccurrencePrinter := natBitEncoding
abbrev BooleanCSPAffinePhaseOccurrencePrinter.F4 := finBitEncoding 4
open BooleanCSPAffinePhaseOccurrencePrinter
abbrev B_booleanCSPAffinePhaseOccurrencePrinter := boolBitEncoding
abbrev BooleanCSPAffinePhaseOccurrencePrinter.PortBits := prodBitEncoding N_booleanCSPAffinePhaseOccurrencePrinter N_booleanCSPAffinePhaseOccurrencePrinter
abbrev BooleanCSPAffinePhaseOccurrencePrinter.UnaryEventBits := prodBitEncoding N_booleanCSPAffinePhaseOccurrencePrinter F4
abbrev BooleanCSPAffinePhaseOccurrencePrinter.PolarEventBits := prodBitEncoding (prodBitEncoding N_booleanCSPAffinePhaseOccurrencePrinter N_booleanCSPAffinePhaseOccurrencePrinter) B_booleanCSPAffinePhaseOccurrencePrinter

/-- One labelled local port becomes a source variable and its fixed
coordinate phase. -/
noncomputable def fixedAffineUnaryOccurrenceProgram :
    Program (ℕ × (ℕ × ℕ)) (ℕ × Fin 4)
      (prodBitEncoding N_booleanCSPAffinePhaseOccurrencePrinter PortBits) UnaryEventBits := by
  let source := prodBitEncoding N_booleanCSPAffinePhaseOccurrencePrinter PortBits
  let label := projectFirst N_booleanCSPAffinePhaseOccurrencePrinter PortBits
  let portAndVertex := projectSecond N_booleanCSPAffinePhaseOccurrencePrinter PortBits
  let port := (projectFirst N_booleanCSPAffinePhaseOccurrencePrinter N_booleanCSPAffinePhaseOccurrencePrinter).comp portAndVertex
  let vertex := (projectSecond N_booleanCSPAffinePhaseOccurrencePrinter N_booleanCSPAffinePhaseOccurrencePrinter).comp portAndVertex
  let phase := (fixedAffineUnaryPhaseLookupProgram P language tables).comp
    (label.fanout port)
  exact vertex.fanout phase

/-- The unary occurrence program pairs the vertex with the looked-up phase. -/
@[simp] theorem fixedAffineUnaryOccurrenceProgram_run
    (label port vertex : ℕ) :
    (fixedAffineUnaryOccurrenceProgram P language tables).run
      (label, (port, vertex)) =
      (vertex,
        (fixedAffineUnaryPhaseLookupProgram P language tables).run
          (label, port)) := rfl

/-- Every physical scope port prints exactly one unary phase event. -/
noncomputable def fixedAffineConstraintUnaryEventsProgram :
    Program RawConstraint (List (ℕ × Fin 4))
      RawConstraint.bitEncoding (listBitEncoding UnaryEventBits) :=
  (indexedRetainedWordRow
    (fixedAffineUnaryOccurrenceProgram P language tables)).comp
      (RawConstraint.labelProgram.fanout RawConstraint.scopeProgram)

/-- The unary events program lists the unary phase events of a constraint port by port. -/
@[simp] theorem fixedAffineConstraintUnaryEventsProgram_run
    (item : RawConstraint) :
    (fixedAffineConstraintUnaryEventsProgram P language tables).run
      item =
      item.scope.mapIdx fun port vertex =>
        (vertex,
          (fixedAffineUnaryPhaseLookupProgram P language tables).run
            (item.label, port)) := by
  simp [fixedAffineConstraintUnaryEventsProgram]

/-- One labelled ordered pair of physical ports prints its two
numeric variable IDs and its fixed local polar coefficient. -/
noncomputable def fixedAffinePolarOccurrenceProgram :
    Program (ℕ × ((ℕ × ℕ) × (ℕ × ℕ)))
      ((ℕ × ℕ) × Bool)
      (prodBitEncoding N_booleanCSPAffinePhaseOccurrencePrinter (prodBitEncoding PortBits PortBits))
      PolarEventBits := by
  let source := prodBitEncoding N_booleanCSPAffinePhaseOccurrencePrinter (prodBitEncoding PortBits PortBits)
  let label := projectFirst N_booleanCSPAffinePhaseOccurrencePrinter (prodBitEncoding PortBits PortBits)
  let pair := projectSecond N_booleanCSPAffinePhaseOccurrencePrinter (prodBitEncoding PortBits PortBits)
  let first := (projectFirst PortBits PortBits).comp pair
  let second := (projectSecond PortBits PortBits).comp pair
  let firstPort := (projectFirst N_booleanCSPAffinePhaseOccurrencePrinter N_booleanCSPAffinePhaseOccurrencePrinter).comp first
  let secondPort := (projectFirst N_booleanCSPAffinePhaseOccurrencePrinter N_booleanCSPAffinePhaseOccurrencePrinter).comp second
  let first_vertex := (projectSecond N_booleanCSPAffinePhaseOccurrencePrinter N_booleanCSPAffinePhaseOccurrencePrinter).comp first
  let second_vertex := (projectSecond N_booleanCSPAffinePhaseOccurrencePrinter N_booleanCSPAffinePhaseOccurrencePrinter).comp second
  let coefficient := (fixedAffinePolarLookupProgram P language tables).comp
    (label.fanout (firstPort.fanout secondPort))
  exact (first_vertex.fanout second_vertex).fanout coefficient

/-- The polar occurrence program pairs the two vertices with the looked-up polar phase. -/
@[simp] theorem fixedAffinePolarOccurrenceProgram_run
    (label firstPort first_vertex secondPort second_vertex : ℕ) :
    (fixedAffinePolarOccurrenceProgram P language tables).run
      (label, ((firstPort, first_vertex),
        (secondPort, second_vertex))) =
      ((first_vertex, second_vertex),
        (fixedAffinePolarLookupProgram P language tables).run
          (label, (firstPort, secondPort))) := rfl

/-- Every ordered pair of physical scope ports prints one polar
event. The Cartesian row remains empty at zero arity. -/
noncomputable def fixedAffineConstraintPolarEventsProgram :
    Program RawConstraint (List ((ℕ × ℕ) × Bool))
      RawConstraint.bitEncoding (listBitEncoding PolarEventBits) := by
  let scope := RawConstraint.scopeProgram
  let ports := (enumerateFramedList N_booleanCSPAffinePhaseOccurrencePrinter).comp scope
  let pairs := (cartesianFramedList PortBits PortBits).comp
    (ports.fanout ports)
  let labelled := RawConstraint.labelProgram.fanout pairs
  exact (retainedWordRow
    (fixedAffinePolarOccurrenceProgram P language tables)).comp labelled

/-- The polar events program lists the polar events of a constraint. -/
@[simp] theorem fixedAffineConstraintPolarEventsProgram_run
    (item : RawConstraint) :
    (fixedAffineConstraintPolarEventsProgram P language tables).run
      item =
      (item.scope.mapIdx fun port vertex => (port, vertex)).flatMap
        (fun first =>
          (item.scope.mapIdx fun port vertex => (port, vertex)).map
            (fun second =>
              ((first.2, second.2),
                (fixedAffinePolarLookupProgram P language tables).run
                  (item.label, (first.1, second.1))))) := by
  simp [fixedAffineConstraintPolarEventsProgram,
    List.flatMap_def, Function.comp_def]
  congr 1

/-- Physical unary phase events from every constraint, in source
constraint and port order. -/
noncomputable def fixedAffineAllUnaryEventsProgram :
    Program RawInstance (List (ℕ × Fin 4))
      RawInstance.complexityBitEncoding
      (listBitEncoding UnaryEventBits) :=
  (flattenFramedList UnaryEventBits).comp
    ((mapFramedList
      (fixedAffineConstraintUnaryEventsProgram P language tables)).comp
        RawInstance.constraintsFrameProgram)

/-- The all-unary-events program collects the unary events of all constraints. -/
@[simp] theorem fixedAffineAllUnaryEventsProgram_run
    (code : RawInstance) :
    (fixedAffineAllUnaryEventsProgram P language tables).run code =
      code.constraints.flatMap
        (fixedAffineConstraintUnaryEventsProgram P language tables).run :=
  rfl

/-- Physical ordered polar events from every constraint, in source
constraint and port-pair order. -/
noncomputable def fixedAffineAllPolarEventsProgram :
    Program RawInstance (List ((ℕ × ℕ) × Bool))
      RawInstance.complexityBitEncoding
      (listBitEncoding PolarEventBits) :=
  (flattenFramedList PolarEventBits).comp
    ((mapFramedList
      (fixedAffineConstraintPolarEventsProgram P language tables)).comp
        RawInstance.constraintsFrameProgram)

/-- The all-polar-events program collects the polar events of all constraints. -/
@[simp] theorem fixedAffineAllPolarEventsProgram_run
    (code : RawInstance) :
    (fixedAffineAllPolarEventsProgram P language tables).run code =
      code.constraints.flatMap
        (fixedAffineConstraintPolarEventsProgram P language tables).run :=
  rfl

end SymPlGH.Bridge
