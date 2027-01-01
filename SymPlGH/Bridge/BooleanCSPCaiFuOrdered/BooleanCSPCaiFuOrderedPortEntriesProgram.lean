module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedNumericFold
public import SymPlGH.Complexity.Structured.FramedListPrefixRange

/-!
# Source-paid original port path entries

The chosen right occurrence's physically framed port list pays for
every adjacent sector. A binary requested step count is clamped to
the available suffix length on malformed inputs, so the generator
cannot expand exponentially from that binary count.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuOrderedPortEntriesProgram := natBitEncoding
abbrev BooleanCSPCaiFuOrderedPortEntriesProgram.NN := prodBitEncoding N_booleanCSPCaiFuOrderedPortEntriesProgram N_booleanCSPCaiFuOrderedPortEntriesProgram
open BooleanCSPCaiFuOrderedPortEntriesProgram
abbrev BooleanCSPCaiFuOrderedPortEntriesProgram.NNN := prodBitEncoding N_booleanCSPCaiFuOrderedPortEntriesProgram NN
abbrev R_booleanCSPCaiFuOrderedPortEntriesProgram := numericRowBitEncoding
abbrev BooleanCSPCaiFuOrderedPortEntriesProgram.LR := listBitEncoding R_booleanCSPCaiFuOrderedPortEntriesProgram
abbrev LN_booleanCSPCaiFuOrderedPortEntriesProgram := listBitEncoding N_booleanCSPCaiFuOrderedPortEntriesProgram
abbrev BooleanCSPCaiFuOrderedPortEntriesProgram.Sides := prodBitEncoding LR LR
abbrev Entry_booleanCSPCaiFuOrderedPortEntriesProgram := prodBitEncoding N_booleanCSPCaiFuOrderedPortEntriesProgram NN
abbrev Input_booleanCSPCaiFuOrderedPortEntriesProgram := prodBitEncoding numericCodeBitEncoding NNN

/-- One source interval offset becomes a literal original row and
adjacent ordered port pair. -/
noncomputable def caiFuOrderedPortEntryProgram :
    Program ((ℕ × ℕ) × ℕ) (ℕ × (ℕ × ℕ))
      (prodBitEncoding NN N_booleanCSPCaiFuOrderedPortEntriesProgram) Entry_booleanCSPCaiFuOrderedPortEntriesProgram := by
  let selectedStart : Program _ (ℕ × ℕ)
      (prodBitEncoding NN N_booleanCSPCaiFuOrderedPortEntriesProgram) NN :=
    projectFirst NN N_booleanCSPCaiFuOrderedPortEntriesProgram
  let offset : Program _ ℕ (prodBitEncoding NN N_booleanCSPCaiFuOrderedPortEntriesProgram) N_booleanCSPCaiFuOrderedPortEntriesProgram :=
    projectSecond NN N_booleanCSPCaiFuOrderedPortEntriesProgram
  let selected : Program _ ℕ (prodBitEncoding NN N_booleanCSPCaiFuOrderedPortEntriesProgram) N_booleanCSPCaiFuOrderedPortEntriesProgram :=
    (projectFirst N_booleanCSPCaiFuOrderedPortEntriesProgram N_booleanCSPCaiFuOrderedPortEntriesProgram).comp selectedStart
  let start : Program _ ℕ (prodBitEncoding NN N_booleanCSPCaiFuOrderedPortEntriesProgram) N_booleanCSPCaiFuOrderedPortEntriesProgram :=
    (projectSecond N_booleanCSPCaiFuOrderedPortEntriesProgram N_booleanCSPCaiFuOrderedPortEntriesProgram).comp selectedStart
  let first : Program _ ℕ (prodBitEncoding NN N_booleanCSPCaiFuOrderedPortEntriesProgram) N_booleanCSPCaiFuOrderedPortEntriesProgram :=
    add.comp (start.fanout offset)
  exact selected.fanout (first.fanout (successor.comp first))

/-- The port entry program pairs the selected row with the ports at the offset. -/
@[simp] theorem caiFuOrderedPortEntryProgram_run
    (selected start offset : ℕ) :
    caiFuOrderedPortEntryProgram.run
      ((selected, start), offset) =
      (selected, (start + offset, start + offset + 1)) := by
  simp [caiFuOrderedPortEntryProgram]

/-- Complete paid list of adjacent original port triples. The
requested count is limited by the chosen row's actual port frames. -/
noncomputable def caiFuOrderedPortEntriesProgram :
    Program (NumericCode × (ℕ × (ℕ × ℕ)))
      (List (ℕ × (ℕ × ℕ))) Input_booleanCSPCaiFuOrderedPortEntriesProgram
      (listBitEncoding Entry_booleanCSPCaiFuOrderedPortEntriesProgram) := by
  let code : Program _ NumericCode Input_booleanCSPCaiFuOrderedPortEntriesProgram numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding NNN
  let controls : Program _ (ℕ × (ℕ × ℕ)) Input_booleanCSPCaiFuOrderedPortEntriesProgram NNN :=
    projectSecond numericCodeBitEncoding NNN
  let selected : Program _ ℕ Input_booleanCSPCaiFuOrderedPortEntriesProgram N_booleanCSPCaiFuOrderedPortEntriesProgram :=
    (projectFirst N_booleanCSPCaiFuOrderedPortEntriesProgram NN).comp controls
  let rest : Program _ (ℕ × ℕ) Input_booleanCSPCaiFuOrderedPortEntriesProgram NN :=
    (projectSecond N_booleanCSPCaiFuOrderedPortEntriesProgram NN).comp controls
  let start : Program _ ℕ Input_booleanCSPCaiFuOrderedPortEntriesProgram N_booleanCSPCaiFuOrderedPortEntriesProgram :=
    (projectFirst N_booleanCSPCaiFuOrderedPortEntriesProgram N_booleanCSPCaiFuOrderedPortEntriesProgram).comp rest
  let steps : Program _ ℕ Input_booleanCSPCaiFuOrderedPortEntriesProgram N_booleanCSPCaiFuOrderedPortEntriesProgram :=
    (projectSecond N_booleanCSPCaiFuOrderedPortEntriesProgram N_booleanCSPCaiFuOrderedPortEntriesProgram).comp rest
  let sides : Program _ (List NumericRow × List NumericRow)
      Input_booleanCSPCaiFuOrderedPortEntriesProgram Sides := (projectSecond N_booleanCSPCaiFuOrderedPortEntriesProgram Sides).comp code
  let right : Program _ (List NumericRow) Input_booleanCSPCaiFuOrderedPortEntriesProgram LR :=
    (projectSecond LR LR).comp sides
  let row : Program _ NumericRow Input_booleanCSPCaiFuOrderedPortEntriesProgram R_booleanCSPCaiFuOrderedPortEntriesProgram :=
    (selectFramedListGetD R_booleanCSPCaiFuOrderedPortEntriesProgram (0, [])).comp
      (selected.fanout right)
  let ports : Program _ (List ℕ) Input_booleanCSPCaiFuOrderedPortEntriesProgram LN_booleanCSPCaiFuOrderedPortEntriesProgram :=
    (projectSecond N_booleanCSPCaiFuOrderedPortEntriesProgram LN_booleanCSPCaiFuOrderedPortEntriesProgram).comp row
  let suffix : Program _ (List ℕ) Input_booleanCSPCaiFuOrderedPortEntriesProgram LN_booleanCSPCaiFuOrderedPortEntriesProgram :=
    (dropVariableFramedList N_booleanCSPCaiFuOrderedPortEntriesProgram).comp (start.fanout ports)
  let offsets : Program _ (List ℕ) Input_booleanCSPCaiFuOrderedPortEntriesProgram LN_booleanCSPCaiFuOrderedPortEntriesProgram :=
    (framedPrefixRange N_booleanCSPCaiFuOrderedPortEntriesProgram).comp (steps.fanout suffix)
  let selectedStart : Program _ (ℕ × ℕ) Input_booleanCSPCaiFuOrderedPortEntriesProgram NN :=
    selected.fanout start
  exact (retainedWordRow caiFuOrderedPortEntryProgram).comp
    (selectedStart.fanout offsets)

/-- The port entries program lists the port entries of the selected row for the given steps. -/
@[simp] theorem caiFuOrderedPortEntriesProgram_run
    (code : NumericCode) (selected start steps : ℕ) :
    caiFuOrderedPortEntriesProgram.run
      (code, (selected, (start, steps))) =
      (List.range
        (min steps
          ((code.2.2[selected]?.getD (0, [])).2.drop start).length)).map
        (fun offset =>
          (selected, (start + offset, start + offset + 1))) := by
  simp [caiFuOrderedPortEntriesProgram]

/-- On a certified selected original row and in-range interval,
the paid generator emits exactly the physical path's port triples. -/
theorem caiFuOrderedPortEntriesProgram_exact
    (base : RawCode)
    (selected : Fin base.right.length)
    (start steps : ℕ)
    (hbound : start + steps <
      (base.right.get selected).ports.length) :
    caiFuOrderedPortEntriesProgram.run
      (base.toNumeric, (selected.val, (start, steps))) =
      caiFuOriginalAdjacentNumericEntries base
        (caiFuOriginalAdjacentRightPath base selected start
          steps hbound) := by
  rw [caiFuOrderedPortEntriesProgram_run]
  have hchosen :
      ((base.toNumeric).2.2[selected.val]?.getD (0, [])).2 =
        (base.right.get selected).ports.map Fin.val := by
    simp [RawCode.toNumeric, Row.toNumeric, List.getElem?_map,
      List.getElem?_eq_getElem selected.isLt]
  rw [hchosen]
  have hlength :
      steps ≤ (((base.right.get selected).ports.map Fin.val).drop
        start).length := by
    simp only [List.length_drop, List.length_map]
    omega
  simp only [min_eq_left hlength]
  unfold caiFuOriginalAdjacentNumericEntries
    caiFuOriginalAdjacentRightPath
  rw [List.map_ofFn]
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rw [← List.ofFn_eq_map]
  apply List.ofFn_inj.mpr
  funext j
  rfl

end SymPlGH.Bridge
