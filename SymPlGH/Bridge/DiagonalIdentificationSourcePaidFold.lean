module

public import SymPlGH.Bridge.DiagonalIdentificationSourceCap

/-!
# Source-paid full routed-identification transcript

The fixed polynomial cap is computed in unary from the physical
occurrence-row word. The fold then prints exactly one inverse-route
table per removed coordinate and the terminal bijective row. This is
a numeric schedule compiler; physical inverse-curl and inverse-route
gadget records remain independent inputs to the later realization.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev DiagonalIdentificationSourcePaidFold.N := natBitEncoding
open DiagonalIdentificationSourcePaidFold
abbrev DiagonalIdentificationSourcePaidFold.L := listBitEncoding N
abbrev DiagonalIdentificationSourcePaidFold.LL := listBitEncoding L
abbrev DiagonalIdentificationSourcePaidFold.Input := prodBitEncoding N L
abbrev DiagonalIdentificationSourcePaidFold.State := prodBitEncoding (prodBitEncoding N L) LL

/-- Standard-TM2 full transcript writer. The only public inputs are
the distinct-variable width and the actual occurrence-label row. -/
noncomputable def numericIdentificationSourcePaidFoldProgram :
    Program (ℕ × List ℕ)
      ((ℕ × List ℕ) × List (List ℕ))
      Input State := by
  let row : Program _ (List ℕ) Input L :=
    projectSecond N L
  let cap : Program _ ℕ Input unaryNatBitEncoding :=
    numericIdentificationSourceCapProgram.comp row
  exact numericIdentificationCappedFoldProgram.comp
    (cap.fanout (Program.identity Input))

/-- The source fold program runs the capped fold with the source cap. -/
@[simp] theorem numericIdentificationSourcePaidFoldProgram_run
    (target : ℕ) (row : List ℕ) :
    numericIdentificationSourcePaidFoldProgram.run
        (target, row) =
      numericIdentificationCappedFoldProgram.run
        (numericIdentificationSourceCapProgram.run row,
          (target, row)) := rfl

/-- On a valid surjection the computed cap never resets the fold.
The transcript is exactly the ordinary source-minus-target fold. -/
theorem numericIdentificationSourcePaidFoldProgram_exact
    {source target : ℕ}
    (index : Fin source → Fin target)
    (hsurj : Function.Surjective index) :
    numericIdentificationSourcePaidFoldProgram.run
        (target,
          List.ofFn (fun port : Fin source => (index port).val)) =
      foldWords numericIdentificationFoldStepProgram.run
        (((target,
          List.ofFn (fun port : Fin source => (index port).val)),
          []), List.replicate (source - target) ()) := by
  let row := List.ofFn fun port : Fin source => (index port).val
  have hle : target ≤ source := by
    simpa using Fintype.card_le_of_surjective index hsurj
  have hmarkers : (row.drop target).length =
      source - target := by
    simp [row, List.length_drop]
  have hprefix : ∀ consumed remaining,
      List.replicate (row.drop target).length () =
        consumed ++ remaining →
      State.size
        (stateAfter numericIdentificationFoldStepProgram.run
          ((target, row), []) consumed) ≤
        numericIdentificationSourceCapProgram.run row := by
    intro consumed remaining hsplit
    apply numericIdentification_sourcePaidPrefixCap
      index hsurj consumed remaining
    simpa only [hmarkers] using hsplit
  rw [numericIdentificationSourcePaidFoldProgram_run]
  rw [numericIdentificationCappedFoldProgram_exact
    (numericIdentificationSourceCapProgram.run row)
    target row hprefix]
  rw [hmarkers]

/-- The printed transcript is the route-row list and terminal row
of a typed schedule with the exact public variable pullback law. -/
theorem exists_numericIdentificationSourcePaidSchedule
    {F : Type} [Field F] {d source target : ℕ}
    (index : Fin source → Fin target)
    (hsurj : Function.Surjective index) :
    ∃ schedule : DiagonalIdentificationSchedule source target,
      (∀ table : (Fin source → Domain d) → F,
        schedule.applyTable table =
          fun assignment => table (assignment ∘ index)) ∧
      numericIdentificationSourcePaidFoldProgram.run
          (target,
            List.ofFn (fun port : Fin source =>
              (index port).val)) =
        ((target, schedule.terminalRow),
          schedule.stepRouteRows) := by
  obtain ⟨schedule, htable, hfold⟩ :=
    exists_numericIdentificationFoldSchedule
      (F := F) (d := d) source target index hsurj
  refine ⟨schedule, htable, ?_⟩
  rw [numericIdentificationSourcePaidFoldProgram_exact index hsurj,
    foldWords_eq_stateAfter]
  simpa using hfold ([] : List (List ℕ))

end SymPlGH.Bridge
