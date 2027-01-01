module

public import SymPlGH.Problem.White.WhiteBigonHostRecipe
public import SymPlGH.Problem.White.WhiteBigonHostIntervalProgram
public import SymPlGH.Problem.White.WhiteBigonOriginalHostClockProgram
public import SymPlGH.Complexity.Structured.FramedListDropLast

/-!
# Assemble the next host from its original contour and paid strips

The selected clock reads the two original host rows. The measured
gap numbers split them while retaining the actual two end corners.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.TwoSorted

/-- The input of the host assembly at a clock: the fielded step, the context, the contour rows and
    the paid strips. -/
abbrev WhiteBigonHostAtClockInput (Context Strip : Type) :=
  FieldedCheckerboardStep × (Context × ((List ℕ × List ℕ) × List Strip))

variable {Context Slot Strip : Type} (contextBits : BitEncoding Context)
  (slotBits : BitEncoding Slot) (stripBits : BitEncoding Strip)
  (decode : Program (Context × ℕ) Slot (prodBitEncoding contextBits natBitEncoding) slotBits)

abbrev N_whiteBigonHostRecipeAtClock := natBitEncoding
abbrev WhiteBigonHostRecipeAtClock.Names := listBitEncoding N_whiteBigonHostRecipeAtClock
open WhiteBigonHostRecipeAtClock
abbrev TwoWords := prodBitEncoding Names Names
abbrev WhiteBigonHostRecipeAtClock.Step := fieldedCheckerboardStepBits
local notation "Word" => listBitEncoding slotBits
local notation "Tail" => prodBitEncoding TwoWords (listBitEncoding stripBits)
local notation "Input" => prodBitEncoding Step (prodBitEncoding contextBits Tail)

/-- Construct the compact host from the same original numbered
slots and the ordered whole-strip operands. -/
def whiteBigonHostRecipeAtClockProgram (side : Bool) (fallback : Slot) :
    Program (WhiteBigonHostAtClockInput Context Strip) (WhiteBigonHostRecipe Slot Strip)
      Input (whiteBigonHostRecipeBits slotBits stripBits) := by
  let step := projectFirst Step (prodBitEncoding contextBits Tail)
  let payload := projectSecond Step (prodBitEncoding contextBits Tail)
  let context := (projectFirst contextBits Tail).comp payload
  let requests := (projectSecond contextBits Tail).comp payload
  let gaps := (projectFirst TwoWords (listBitEncoding stripBits)).comp requests
  let strips := (projectSecond TwoWords (listBitEncoding stripBits)).comp requests
  let parents := whiteBigonOriginalHostRowsAtClockProgram.comp step
  let decodeRow := retainedWordRow decode
  let left := decodeRow.comp (context.fanout
    ((if side then projectSecond Names Names else projectFirst Names Names).comp parents))
  let right := decodeRow.comp (context.fanout
    ((if side then projectFirst Names Names else projectSecond Names Names).comp parents))
  let endSlot := (selectFramedListGetD slotBits fallback).comp
    ((constant Word N_whiteBigonHostRecipeAtClock 0).fanout (reverseFramedList slotBits))
  let p := endSlot.comp left
  let q := endSlot.comp right
  let before := (dropLastFramedList slotBits).comp left
  let after := (dropLastFramedList slotBits).comp right
  let leftWord := (whiteBigonHostIntervalsProgram slotBits).comp
    (before.fanout ((projectFirst Names Names).comp gaps))
  let rightWord := (whiteBigonHostIntervalsProgram slotBits).comp
    (after.fanout ((projectSecond Names Names).comp gaps))
  exact (whiteBigonHostRecipeProgram slotBits stripBits).comp
    ((p.fanout q).fanout ((leftWord.fanout rightWord).fanout strips))

attribute [local irreducible] whiteBigonHostRecipeProgram whiteBigonHostIntervalsProgram
  whiteBigonOriginalHostRowsAtClockProgram

namespace FieldedCheckerboardCutRead

open SymPlGH.Source.MapCode SymPlGH.Source.Permutation

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

end FieldedCheckerboardCutRead

end SymPlGH.Record
