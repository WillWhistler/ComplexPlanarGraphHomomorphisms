module

public import SymPlGH.Problem.Record.RecordOccurrenceLabels
public import SymPlGH.Problem.Record.RecordFirstExtendible
public import SymPlGH.Complexity.Structured.FramedListDedupByKey
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import Mathlib.Data.List.NodupEquivFin

/-!
# A representative-first roster of physical occurrences

Each row names a physical corner and its logical label. Keep
the first occurrence of each label in front, and retain the other
occurrences in their original relative order. The compiled schedule
refers to positions in the representative prefix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- The corner address and its logical label in a source word. -/
abbrev LabelOccurrence := CornerAddress × ℕ

/-- The bit encoding of `LabelOccurrence`, as pairs of `cornerAddressBits` and `natBitEncoding`. -/
abbrev labelOccurrenceBits : BitEncoding LabelOccurrence :=
  prodBitEncoding cornerAddressBits natBitEncoding

local notation "O" => labelOccurrenceBits
local notation "L" => listBitEncoding O
local notation "N" => natBitEncoding
local notation "K" => listBitEncoding N
local notation "Key" => projectSecond cornerAddressBits N
local notation "Chart" => listBitEncoding cornerAddressBits
local notation "Metadata" => prodBitEncoding N K

def OccurrenceRosterCompiler.representativesProgram : Program (List LabelOccurrence) (List LabelOccurrence) L L :=
  dedupFramedListByKey O N Key
open OccurrenceRosterCompiler

def notRepresentativeProgram : Program ((List LabelOccurrence × List LabelOccurrence) × LabelOccurrence)
    Bool (prodBitEncoding (prodBitEncoding L L) O) boolBitEncoding := by
  let source := projectFirst (prodBitEncoding L L) O
  let front := (projectFirst L L).comp source
  let row := projectSecond (prodBitEncoding L L) O
  let index := (firstIndexFramedList O).comp (row.fanout front)
  let limit := (lengthFramedList O).comp front
  exact (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp (lessThan.comp (index.fanout limit))

def putRepresentativesFirstProgram : Program (List LabelOccurrence) (List LabelOccurrence) L L :=
  let remaining := retainedFramedFilter (prodBitEncoding L L) O
    (projectSecond L L) notRepresentativeProgram
  (appendFramedList O).comp (representativesProgram.fanout
    (remaining.comp (representativesProgram.fanout (Program.identity L))))

def representativeIndexProgram : Program (List ℕ × LabelOccurrence) ℕ (prodBitEncoding K O) N :=
  (firstIndexFramedList N).comp (((Key).comp (projectSecond K O)).fanout (projectFirst K O))

/-- Print the chart, its logical arity, and the representative key
position of every occurrence. -/
def occurrenceRosterProgram : Program (List LabelOccurrence)
    (List CornerAddress × (ℕ × List ℕ)) L (prodBitEncoding Chart Metadata) := by
  let labels := (mapFramedList Key).comp representativesProgram
  let logical := (lengthFramedList N).comp labels
  let schedule := (retainedWordRow representativeIndexProgram).comp (labels.fanout putRepresentativesFirstProgram)
  let chart := (mapFramedList (projectFirst cornerAddressBits N)).comp putRepresentativesFirstProgram
  exact chart.fanout (logical.fanout schedule)

end SymPlGH.Record
