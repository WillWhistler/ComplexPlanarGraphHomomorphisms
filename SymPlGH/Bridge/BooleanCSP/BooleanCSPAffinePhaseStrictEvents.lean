module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseOccurrencePrinter
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Statement.FieldListProductProgram

/-!
# Strict local polar events and affine scalar product

The global polar matrix uses all ordered local port pairs. The
quadratic contribution to one variable's unary phase uses each
strict local pair `firstPort < secondPort` once. Both rows are
generated from physical scope frames. Constraint scalars are read
from the same source and multiplied in the fixed exact field.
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

abbrev N_booleanCSPAffinePhaseStrictEvents := natBitEncoding
abbrev BooleanCSPAffinePhaseStrictEvents.PortBits := prodBitEncoding N_booleanCSPAffinePhaseStrictEvents N_booleanCSPAffinePhaseStrictEvents
open BooleanCSPAffinePhaseStrictEvents
abbrev BooleanCSPAffinePhaseStrictEvents.PolarEventBits :=
  prodBitEncoding (prodBitEncoding N_booleanCSPAffinePhaseStrictEvents N_booleanCSPAffinePhaseStrictEvents) boolBitEncoding

/-- Source-paid strict comparison of two enumerated physical port
positions. Variable IDs are retained but do not affect ordering. -/
noncomputable def strictAffinePortPairProgram :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) Bool
      (prodBitEncoding PortBits PortBits) boolBitEncoding := by
  let first := projectFirst PortBits PortBits
  let second := projectSecond PortBits PortBits
  let firstPort := (projectFirst N_booleanCSPAffinePhaseStrictEvents N_booleanCSPAffinePhaseStrictEvents).comp first
  let secondPort := (projectFirst N_booleanCSPAffinePhaseStrictEvents N_booleanCSPAffinePhaseStrictEvents).comp second
  exact lessThan.comp (firstPort.fanout secondPort)

/-- The strict port pair program tests whether the first port precedes the second. -/
@[simp] theorem strictAffinePortPairProgram_run
    (firstPort first_vertex secondPort second_vertex : ℕ) :
    strictAffinePortPairProgram.run
      ((firstPort, first_vertex), (secondPort, second_vertex)) =
        decide (firstPort < secondPort) := rfl

/-- Every strict ordered pair of physical scope ports prints one
local polar event. Repeated variable IDs remain distinct ports. -/
noncomputable def fixedAffineConstraintStrictPolarEventsProgram :
    Program RawConstraint (List ((ℕ × ℕ) × Bool))
      RawConstraint.bitEncoding
      (listBitEncoding PolarEventBits) := by
  let ports := (enumerateFramedList N_booleanCSPAffinePhaseStrictEvents).comp
    RawConstraint.scopeProgram
  let pairs := (cartesianFramedList PortBits PortBits).comp
    (ports.fanout ports)
  let strictPairs :=
    (filterFramedList strictAffinePortPairProgram).comp pairs
  let labelled := RawConstraint.labelProgram.fanout strictPairs
  exact (retainedWordRow
    (fixedAffinePolarOccurrenceProgram P language tables)).comp labelled

/-- The strict polar events program lists the polar events of a constraint between distinct ports. -/
@[simp] theorem fixedAffineConstraintStrictPolarEventsProgram_run
    (item : RawConstraint) :
    (fixedAffineConstraintStrictPolarEventsProgram
      P language tables).run item =
      (((item.scope.mapIdx fun port vertex => (port, vertex)).flatMap
        (fun first =>
          (item.scope.mapIdx fun port vertex => (port, vertex)).map
            (fun second => (first, second)))).filter
        (fun entry => decide (entry.1.1 < entry.2.1))).map
          (fun entry =>
            ((entry.1.2, entry.2.2),
              (fixedAffinePolarLookupProgram P language tables).run
                (item.label, (entry.1.1, entry.2.1)))) := by
  simp [fixedAffineConstraintStrictPolarEventsProgram,
    List.flatMap_def, Function.comp_def]
  congr 1

/-- All strict local pair events, retaining constraint and physical
port-pair order. -/
noncomputable def fixedAffineAllStrictPolarEventsProgram :
    Program RawInstance (List ((ℕ × ℕ) × Bool))
      RawInstance.complexityBitEncoding
      (listBitEncoding PolarEventBits) :=
  (flattenFramedList PolarEventBits).comp
    ((mapFramedList
      (fixedAffineConstraintStrictPolarEventsProgram
        P language tables)).comp
      RawInstance.constraintsFrameProgram)

/-- The strict polar events of an instance are those of its constraints, concatenated. -/
@[simp] theorem fixedAffineAllStrictPolarEventsProgram_run
    (code : RawInstance) :
    (fixedAffineAllStrictPolarEventsProgram
      P language tables).run code =
      code.constraints.flatMap
        (fixedAffineConstraintStrictPolarEventsProgram
          P language tables).run := rfl

/-- The fixed scalar of each constraint occurrence is multiplied in
source order, including nullary constraints. -/
noncomputable def fixedAffineAllScalarsProgram :
    Program RawInstance P.K
      RawInstance.complexityBitEncoding P.bitEncoding :=
  P.fieldListProduct.comp
    ((mapFramedList
      ((fixedAffineScalarLookupProgram P language tables).comp
        RawConstraint.labelProgram)).comp
      RawInstance.constraintsFrameProgram)

/-- The all-scalars program returns the product of the looked-up scalars of the labels of all
    constraints. -/
@[simp] theorem fixedAffineAllScalarsProgram_run
    (code : RawInstance) :
    (fixedAffineAllScalarsProgram P language tables).run code =
      (code.constraints.map fun item =>
        (fixedAffineScalarLookupProgram P language tables).run
          item.label).prod := rfl

/-- On checked sources, the physical scalar product is the exact
scalar factor of the canonical affine packet. -/
theorem fixedAffineAllScalarsProgram_checked
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    (fixedAffineAllScalarsProgram P language tables).run code =
      ∏ constraint : Fin code.constraints.length,
        tables.scalar (code.labelAt hwell constraint) := by
  rw [fixedAffineAllScalarsProgram_run]
  conv_lhs => rw [code.constraints_eq_ofFn_constraintAt]
  rw [List.map_ofFn, List.prod_ofFn]
  apply Finset.prod_congr rfl
  intro constraint _
  exact fixedAffineScalarLookupProgram_valid P language tables
    (code.labelAt hwell constraint)

end SymPlGH.Bridge
