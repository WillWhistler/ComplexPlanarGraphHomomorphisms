module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhasePolarMatrixProgram
public import SymPlGH.Complexity.Structured.BooleanPhaseTable

/-!
# Source-paid unary phase row for affine Boolean CSPs

For each declared variable, a complete scan of physical unary events
selects its local coordinate phases. A second scan selects strict
local port pairs whose two source IDs both equal that variable. The
finite mod-four table machine adds the selected unary terms and the
even polar corrections. Repeated scope variables are thus counted by
distinct port positions, while nullary constraints contribute no
phase events.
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

abbrev N_booleanCSPAffinePhaseUnaryRowProgram := natBitEncoding
abbrev BooleanCSPAffinePhaseUnaryRowProgram.F4 := phase4BitEncoding
open BooleanCSPAffinePhaseUnaryRowProgram
abbrev BooleanCSPAffinePhaseUnaryRowProgram.UnaryEventBits := prodBitEncoding N_booleanCSPAffinePhaseUnaryRowProgram F4
abbrev UnaryEventsBits := listBitEncoding UnaryEventBits
abbrev PolarEventsBits :=
  listBitEncoding indexedBooleanPairRowEncoding
abbrev BooleanCSPAffinePhaseUnaryRowProgram.PacketBits :=
  prodBitEncoding UnaryEventsBits PolarEventsBits

/-- Mark one physical local phase event when its numeric source
variable matches the requested variable. -/
noncomputable def fixedAffineSelectedUnaryEventProgram :
    Program (ℕ × (ℕ × Fin 4)) BooleanUnaryPhaseRow
      (prodBitEncoding N_booleanCSPAffinePhaseUnaryRowProgram UnaryEventBits) unaryPhaseRowEncoding := by
  let vertex := projectFirst N_booleanCSPAffinePhaseUnaryRowProgram UnaryEventBits
  let event := projectSecond N_booleanCSPAffinePhaseUnaryRowProgram UnaryEventBits
  let eventVertex := (projectFirst N_booleanCSPAffinePhaseUnaryRowProgram F4).comp event
  let phase := (projectSecond N_booleanCSPAffinePhaseUnaryRowProgram F4).comp event
  let hit := equal.comp (eventVertex.fanout vertex)
  exact hit.fanout phase

/-- The selected unary event program flags whether the event is at the vertex and keeps its phase. -/
@[simp] theorem fixedAffineSelectedUnaryEventProgram_run
    (vertex eventVertex : ℕ) (phase : Fin 4) :
    fixedAffineSelectedUnaryEventProgram.run
      (vertex, (eventVertex, phase)) =
        (decide (eventVertex = vertex), phase) := rfl

/-- Mark one strict local polar event when both numeric source
variables match the requested variable. The finite phase backend
adds two exactly when the event bit and both marks are true. -/
noncomputable def fixedAffineSelectedStrictPairEventProgram :
    Program (ℕ × IndexedBooleanPairRow) BooleanPairPhaseRow
      (prodBitEncoding N_booleanCSPAffinePhaseUnaryRowProgram indexedBooleanPairRowEncoding)
      pairPhaseRowEncoding := by
  let event := projectSecond N_booleanCSPAffinePhaseUnaryRowProgram indexedBooleanPairRowEncoding
  let vertex := projectFirst N_booleanCSPAffinePhaseUnaryRowProgram indexedBooleanPairRowEncoding
  let eventPair := (projectFirst (prodBitEncoding N_booleanCSPAffinePhaseUnaryRowProgram N_booleanCSPAffinePhaseUnaryRowProgram)
    boolBitEncoding).comp event
  let first_vertex := (projectFirst N_booleanCSPAffinePhaseUnaryRowProgram N_booleanCSPAffinePhaseUnaryRowProgram).comp eventPair
  let second_vertex := (projectSecond N_booleanCSPAffinePhaseUnaryRowProgram N_booleanCSPAffinePhaseUnaryRowProgram).comp eventPair
  let bit := (projectSecond (prodBitEncoding N_booleanCSPAffinePhaseUnaryRowProgram N_booleanCSPAffinePhaseUnaryRowProgram)
    boolBitEncoding).comp event
  let firstHit := equal.comp (first_vertex.fanout vertex)
  let secondHit := equal.comp (second_vertex.fanout vertex)
  exact (firstHit.fanout secondHit).fanout bit

/-- The selected pair event program flags which endpoints are at the vertex and keeps the bit. -/
@[simp] theorem fixedAffineSelectedStrictPairEventProgram_run
    (vertex first_vertex second_vertex : ℕ) (bit : Bool) :
    fixedAffineSelectedStrictPairEventProgram.run
      (vertex, ((first_vertex, second_vertex), bit)) =
      ((decide (first_vertex = vertex),
        decide (second_vertex = vertex)), bit) := rfl

/-- Sum every phase contribution at one declared numeric variable.
The scans are paid for by the two physical event lists. -/
noncomputable def fixedAffineVariablePhaseProgram :
    Program ((List (ℕ × Fin 4) × List IndexedBooleanPairRow) × ℕ)
      (Fin 4)
      (prodBitEncoding PacketBits N_booleanCSPAffinePhaseUnaryRowProgram) F4 := by
  let packet := projectFirst PacketBits N_booleanCSPAffinePhaseUnaryRowProgram
  let vertex := projectSecond PacketBits N_booleanCSPAffinePhaseUnaryRowProgram
  let unaryEvents := (projectFirst UnaryEventsBits
    PolarEventsBits).comp packet
  let pairEvents := (projectSecond UnaryEventsBits
    PolarEventsBits).comp packet
  let unaryRows := (retainedWordRow
    fixedAffineSelectedUnaryEventProgram).comp
      (vertex.fanout unaryEvents)
  let pair_rows := (retainedWordRow
    fixedAffineSelectedStrictPairEventProgram).comp
      (vertex.fanout pairEvents)
  exact booleanPhaseTableProgram.comp
    (unaryRows.fanout pair_rows)

/-- The variable phase program evaluates the phase table on the unary events and the pair events,
    each flagged by whether its endpoints lie at the given variable. -/
@[simp] theorem fixedAffineVariablePhaseProgram_run
    (unaryEvents : List (ℕ × Fin 4))
    (pairEvents : List IndexedBooleanPairRow)
    (vertex : ℕ) :
    fixedAffineVariablePhaseProgram.run
      ((unaryEvents, pairEvents), vertex) =
      booleanPhaseTable
        (unaryEvents.map fun event =>
          (decide (event.1 = vertex), event.2))
        (pairEvents.map fun event =>
          ((decide (event.1.1 = vertex),
            decide (event.1.2 = vertex)), event.2)) := rfl

/-- Complete unary phase row, in declared variable order. The
unary variable bound pays for every physical output frame. -/
noncomputable def fixedAffineGlobalUnaryPhaseRowProgram :
    Program RawInstance (List (Fin 4))
      RawInstance.complexityBitEncoding
      (listBitEncoding F4) :=
  (retainedWordRow fixedAffineVariablePhaseProgram).comp
    (((fixedAffineAllUnaryEventsProgram P language tables).fanout
      (fixedAffineAllStrictPolarEventsProgram
        P language tables)).fanout
          (unaryRange.comp RawInstance.variableCountUnaryProgram))

/-- The unary phase row program lists the phase of each variable of the instance. -/
@[simp] theorem fixedAffineGlobalUnaryPhaseRowProgram_run
    (code : RawInstance) :
    (fixedAffineGlobalUnaryPhaseRowProgram
      P language tables).run code =
      (List.range code.variableCount).map fun vertex =>
        fixedAffineVariablePhaseProgram.run
          (((fixedAffineAllUnaryEventsProgram
              P language tables).run code,
            (fixedAffineAllStrictPolarEventsProgram
              P language tables).run code), vertex) := by
  simp [fixedAffineGlobalUnaryPhaseRowProgram]

end SymPlGH.Bridge
