module

public import SymPlGH.Source.Numeric.NumericWhiteBigonParallelContacts
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.Natural
public import Mathlib.Data.List.Sort

/-!
# Select straddling contacts from the two printed banks

The left bank is scanned in its original order. A mark contributes
one contact when its original mate is on the opposite bank.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured

abbrev N_whiteBigonStraddlerScan := natBitEncoding
abbrev WhiteBigonStraddlerScan.Names := listBitEncoding N_whiteBigonStraddlerScan
open WhiteBigonStraddlerScan
abbrev Gate_whiteBigonStraddlerScan := prodBitEncoding N_whiteBigonStraddlerScan N_whiteBigonStraddlerScan
abbrev Contact_whiteBigonStraddlerScan := numericSweptContactBits
abbrev WhiteBigonStraddlerScan.Contacts := listBitEncoding Contact_whiteBigonStraddlerScan
abbrev WhiteBigonStraddlerScan.Banks := prodBitEncoding Names (prodBitEncoding Names (prodBitEncoding Names Gate_whiteBigonStraddlerScan))
abbrev Input_whiteBigonStraddlerScan := prodBitEncoding Banks Names

/-- Original mate row, original forward names, right-bank marks
and selected gate, followed by the ordered inward left-bank marks. -/
abbrev WhiteBigonBankRows := (List ℕ × (List ℕ × (List ℕ × SweptWireAddress))) × List ℕ

/-- The bit encoding of `WhiteBigonBankRows`. -/
abbrev whiteBigonBankRowsBits : BitEncoding WhiteBigonBankRows := Input_whiteBigonStraddlerScan

def straddlerScanStep : Program
    ((List ℕ × (List ℕ × (List ℕ × SweptWireAddress))) × ℕ) (List NumericSweptContact)
    (prodBitEncoding Banks N_whiteBigonStraddlerScan) Contacts := by
  let keep := projectFirst Banks N_whiteBigonStraddlerScan
  let dart := projectSecond Banks N_whiteBigonStraddlerScan
  let tail := (projectSecond Names (prodBitEncoding Names (prodBitEncoding Names Gate_whiteBigonStraddlerScan))).comp keep
  let banks := (projectSecond Names (prodBitEncoding Names Gate_whiteBigonStraddlerScan)).comp tail
  let mates := (projectFirst Names (prodBitEncoding Names (prodBitEncoding Names Gate_whiteBigonStraddlerScan))).comp keep
  let forward := (projectFirst Names (prodBitEncoding Names Gate_whiteBigonStraddlerScan)).comp tail
  let right := (projectFirst Names Gate_whiteBigonStraddlerScan).comp banks
  let gate := (projectSecond Names Gate_whiteBigonStraddlerScan).comp banks
  let mate := (selectFramedListGetD N_whiteBigonStraddlerScan 0).comp (dart.fanout mates)
  let matchIndex := (firstIndexFramedList N_whiteBigonStraddlerScan).comp (mate.fanout right)
  let length := (lengthFramedList N_whiteBigonStraddlerScan).comp right
  let selected := lessThan.comp (matchIndex.fanout length)
  let name := (selectFramedListGetD N_whiteBigonStraddlerScan 0).comp (dart.fanout forward)
  let request := (singletonFramedList Contact_whiteBigonStraddlerScan).comp (name.fanout gate)
  exact (selectByBool Contacts).comp (selected.fanout
    (request.fanout (constant (prodBitEncoding Banks N_whiteBigonStraddlerScan) Contacts [])))

/-- Issue one original forward contact for each selected left mark,
in the same order. -/
def whiteBigonStraddlerRequestsProgram : Program WhiteBigonBankRows
    (List NumericSweptContact) whiteBigonBankRowsBits Contacts :=
  (flattenFramedList Contact_whiteBigonStraddlerScan).comp (retainedWordRow straddlerScanStep)

end SymPlGH.Record
