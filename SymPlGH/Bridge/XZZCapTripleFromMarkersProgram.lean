module

public import SymPlGH.Bridge.XZZCapTripleIntegerRecurrence
public import SymPlGH.Bridge.XZZExplicitExponentWordsProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import Mathlib.Tactic

/-!
# Source-paid XZZ rational cap rows

The outer physical source degree produces the explicit exponent-word
row list. Its actual frames pay for the cap-row count; a retained list
of one marker per row pays for each integer recurrence prefix.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH.XZZ
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev U_xZZCapTripleFromMarkersProgram := listBitEncoding unitBitEncoding
abbrev N_xZZCapTripleFromMarkersProgram := natBitEncoding
abbrev XZZCapTripleFromMarkersProgram.W := (List Unit × List Unit) × List Unit
open XZZCapTripleFromMarkersProgram
abbrev XZZCapTripleFromMarkersProgram.WE := prodBitEncoding (prodBitEncoding U_xZZCapTripleFromMarkersProgram U_xZZCapTripleFromMarkersProgram) U_xZZCapTripleFromMarkersProgram
abbrev XZZCapTripleFromMarkersProgram.WL := listBitEncoding WE
abbrev XZZCapTripleFromMarkersProgram.T := prodBitEncoding
  (prodBitEncoding ratBitEncoding ratBitEncoding)
  ratBitEncoding

/-- One physical unit marker for each printed exponent-word row. -/
noncomputable def xzzCapRowMarkersProgram :
    Program (List W) (List Unit) WL U_xZZCapTripleFromMarkersProgram :=
  mapFramedList (constant WE unitBitEncoding ())

/-- The row markers program lists one marker per word. -/
@[simp] theorem xzzCapRowMarkersProgram_run
    (words : List W) :
    xzzCapRowMarkersProgram.run words =
      List.replicate words.length () := by
  change words.map (fun _ => ()) = _
  simp

/-- At a physical row index, take exactly that many retained markers
and run the integral cap recurrence. -/
noncomputable def xzzCapTripleAtRowIndexProgram :
    Program (List Unit × ℕ) ((ℚ × ℚ) × ℚ)
      (prodBitEncoding U_xZZCapTripleFromMarkersProgram N_xZZCapTripleFromMarkersProgram) T :=
  xzzCapTripleAtMarkersProgram.comp
    ((takeFramedList unitBitEncoding).comp
      (swapProduct U_xZZCapTripleFromMarkersProgram N_xZZCapTripleFromMarkersProgram))

/-- The cap triple at a row index is the triple of capped transfers. -/
@[simp] theorem xzzCapTripleAtRowIndexProgram_run
    (markers : List Unit) (index : ℕ) :
    xzzCapTripleAtRowIndexProgram.run (markers, index) =
      ((xzzCappedTransfer (min index markers.length + 1) 0,
        xzzCappedTransfer (min index markers.length + 1) 1),
        xzzCappedTransfer (min index markers.length + 1) 2) := by
  simp [xzzCapTripleAtRowIndexProgram]

theorem xzzCapTriplesFromWords_run
    (words : List W) :
    (retainedWordRow xzzCapTripleAtRowIndexProgram).run
      (xzzCapRowMarkersProgram.run words,
        xzzExponentWordRowPositionsProgram.run words) =
      (List.range words.length).map fun row =>
        ((xzzCappedTransfer (row + 1) 0,
          xzzCappedTransfer (row + 1) 1),
          xzzCappedTransfer (row + 1) 2) := by
  rw [xzzCapRowMarkersProgram_run,
    xzzExponentWordRowPositionsProgram_run,
    retainedWordRow_run]
  apply List.map_congr_left
  intro row hrow
  have hlt := List.mem_range.mp hrow
  rw [xzzCapTripleAtRowIndexProgram_run]
  simp only [List.length_replicate]
  rw [Nat.min_eq_left (Nat.le_of_lt hlt)]

/-- Print one rational cap triple for every physical exponent-word
frame. -/
noncomputable def xzzCapTriplesFromWordsProgram :
    Program (List W) (List ((ℚ × ℚ) × ℚ)) WL
      (listBitEncoding T) := by
  let markers := xzzCapRowMarkersProgram
  let indices := xzzExponentWordRowPositionsProgram
  let raw := (retainedWordRow xzzCapTripleAtRowIndexProgram).comp
    (markers.fanout indices)
  exact raw.transport
    (fun words =>
      (List.range words.length).map fun row =>
        ((xzzCappedTransfer (row + 1) 0,
          xzzCappedTransfer (row + 1) 1),
          xzzCappedTransfer (row + 1) 2))
    (by intro words;
        change (retainedWordRow xzzCapTripleAtRowIndexProgram).run
          (markers.run words, indices.run words) = _
        exact xzzCapTriplesFromWords_run _)

/-- The cap triples program lists the cap triple of every row. -/
@[simp] theorem xzzCapTriplesFromWordsProgram_run
    (words : List W) :
    xzzCapTriplesFromWordsProgram.run words =
      (List.range words.length).map fun row =>
          ((xzzCappedTransfer (row + 1) 0,
            xzzCappedTransfer (row + 1) 1),
            xzzCappedTransfer (row + 1) 2) := rfl

end SymPlGH.Bridge
