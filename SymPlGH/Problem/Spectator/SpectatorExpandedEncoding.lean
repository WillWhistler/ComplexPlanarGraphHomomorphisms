module

public import SymPlGH.Problem.Spectator.SpectatorExpandedPalette
public import SymPlGH.Problem.Cyclic.CyclicTaggedEncoding
public import SymPlGH.Problem.TwoSorted.TwoSortedWordLabelWriter

/-!
# Exact encoding changes for the expanded palette

The two representations have the identical plane graph, with literal
tag pairs in one and their finite labels in the other. The fixed
lookup tables process every physically present occurrence.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.Spectator.CyclicTaggedInput

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open scoped Classical

noncomputable section

variable {l r period : ℕ} {P : Presentation l r} {R : ResiduePalette P}

abbrev TaggedPair (size period : ℕ) := Fin size × Fin period
abbrev WordRowsBits_spectatorExpandedEncoding (size : ℕ) := listBitEncoding (listBitEncoding (finBitEncoding size))
abbrev NumericRowsBits := listBitEncoding (listBitEncoding natBitEncoding)

def tagIndexValue {A : Type} {valid : A → Prop} {size : ℕ}
    (number : {a // valid a} ≃ Fin size) (a : A) : ℕ :=
  if allowed : valid a then (number ⟨a,allowed⟩).val else 0

theorem tagIndexValue_map {A : Type} {valid : A → Prop} {size : ℕ}
    (number : {a // valid a} ≃ Fin size) (row : List A) (legal : ∀ a ∈ row, valid a) :
    row.map (tagIndexValue number) = (encodeTags number row legal).map Fin.val := by
  calc
    _ = row.attach.map (fun a => tagIndexValue number a.val) := List.attach_map_val.symm
    _ = _ := by
      simp only [encodeTags,List.attachWith_eq_map_attach,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro a _
      exact dite_eq_left (legal a.val a.property)

def writeTagRowsProgram {size period width : ℕ} {valid : TaggedPair size period → Prop}
    (number : {a // valid a} ≃ Fin width) :
    Program (CyclicMarkRows size period) MarkRows (cyclicMarkRowsBits size period) NumericRowsBits :=
  mapFramedList (mapFramedList (ofFiniteDomain (cyclicMarkEntryBits size period) natBitEncoding
    (tagIndexValue number)))

theorem writeTagRowsProgram_run {size period width : ℕ} {valid : TaggedPair size period → Prop}
    (number : {a // valid a} ≃ Fin width) (rows : CyclicMarkRows size period) :
    (writeTagRowsProgram number).run rows = rows.map (List.map (tagIndexValue number)) := by
  simp only [writeTagRowsProgram,mapFramedList_run]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Write the official expanded instance by a fixed label lookup at
each source-paid tagged placement. -/
def expandProgram (positive : 0 < period) :
    Program (SymPlGH.TwoSorted.CyclicTaggedInput R period) (ResidueInput (expandedResidue R period positive))
      (SymPlGH.TwoSorted.CyclicTaggedInput.bits R period) (residueInputBits (expandedResidue R period positive)) := by
  let Q := expandedPresentation R period
  let raw := (((writeTagRowsProgram (leftTagNumber R period)).parallel
    (writeTagRowsProgram (rightTagNumber R period))).mapSecond publicInputBits).comp
      (SymPlGH.TwoSorted.CyclicTaggedInput.recordProgram R period)
  have read (input : SymPlGH.TwoSorted.CyclicTaggedInput R period) :
      raw.run input = (expand positive input).val.publicRecord := by
    simp only [raw,Program.comp_run,Program.mapSecond_run,Program.parallel_run,
      SymPlGH.TwoSorted.CyclicTaggedInput.recordProgram_run,SymPlGH.TwoSorted.CyclicTaggedInput.record,
      writeTagRowsProgram_run,FieldedInput.publicRecord,List.map_ofFn,Function.comp_def]
    congr 1
    · apply congrArg₂ Prod.mk
      · apply congrArg List.ofFn
        funext v
        exact tagIndexValue_map (leftTagNumber R period) (input.left v) (input.leftLift v)
      · apply congrArg List.ofFn
        funext v
        exact tagIndexValue_map (rightTagNumber R period) (input.right v) (input.rightLift v)
  let certified := raw.certifyOutput (predicate := FieldedRecordValid Q)
    (fun input => read input ▸ (expand positive input).val.publicRecord_valid)
  let decoded := ((certifiedRecordToFieldedProgram Q).comp certified).transport
    (fun input => (expand positive input).val) (fun input => by
      apply FieldedInput.publicRecord_injective Q
      change (CertifiedFieldedRecord.toFieldedInput (certified.run input)).publicRecord = _
      rw [CertifiedFieldedRecord.toFieldedInput_publicRecord]
      exact read input)
  exact decoded.certifyOutput (predicate := (expandedResidue R period positive).Law)
    (fun input => (expand positive input).property)

/-- The expansion program computes the spectator expansion of a cyclic tagged input. -/
@[simp] theorem expandProgram_run (positive : 0 < period) (input : SymPlGH.TwoSorted.CyclicTaggedInput R period) :
    (expandProgram positive).run input = expand positive input := rfl

def readTagRowsProgram {size period width : ℕ} {valid : TaggedPair size period → Prop}
    (number : {a // valid a} ≃ Fin width) :
    Program (List (List (Fin width))) (CyclicMarkRows size period) (WordRowsBits_spectatorExpandedEncoding width)
      (cyclicMarkRowsBits size period) :=
  mapFramedList (mapFramedList (ofFiniteDomain (finBitEncoding width) (cyclicMarkEntryBits size period)
    (fun i => (number.symm i).val)))

theorem readTagRowsProgram_run {size period width : ℕ} {valid : TaggedPair size period → Prop}
    (number : {a // valid a} ≃ Fin width) (rows : List (List (Fin width))) :
    (readTagRowsProgram number).run rows = rows.map (decodeTags number) := by
  simp only [readTagRowsProgram,mapFramedList_run]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Parse the actual expanded mark labels back to the full tag pairs,
with the plane graph and all physical row positions preserved. -/
def collapseProgram (positive : 0 < period) :
    Program (ResidueInput (expandedResidue R period positive)) (SymPlGH.TwoSorted.CyclicTaggedInput R period)
      (residueInputBits (expandedResidue R period positive)) (SymPlGH.TwoSorted.CyclicTaggedInput.bits R period) := by
  let Q := expandedPresentation R period
  let raw := (((readTagRowsProgram (leftTagNumber R period)).parallel
    (readTagRowsProgram (rightTagNumber R period))).mapSecond publicInputBits).comp
      (typedWordRecordProgram Q)
  have read (input : ResidueInput (expandedResidue R period positive)) :
      raw.run input.val = (collapse positive input).record := by
    simp only [raw,Program.comp_run,Program.mapSecond_run,Program.parallel_run,typedWordRecordProgram_run,
      typedWordRecord,readTagRowsProgram_run,List.map_ofFn,Function.comp_def,
      SymPlGH.TwoSorted.CyclicTaggedInput.record,collapse]
  exact Program.ofPolytime _ _ (collapse positive)
    (SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := Subtype.val) (function := collapse positive) (raw := raw.polytime)
      (fun _ => rfl) (fun input => by rw [read input]; rfl))

/-- Running `collapseProgram` on `input` returns `collapse positive input`. -/
@[simp] theorem collapseProgram_run (positive : 0 < period)
    (input : ResidueInput (expandedResidue R period positive)) :
    (collapseProgram positive).run input = collapse positive input := rfl

end
end SymPlGH.TwoSorted.Spectator.CyclicTaggedInput
