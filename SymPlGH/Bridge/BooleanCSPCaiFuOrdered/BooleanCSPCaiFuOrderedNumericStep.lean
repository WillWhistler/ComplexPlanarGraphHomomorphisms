module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedNumericControls

/-!
# One total numeric adjacent-sector transition

The selected right-row port pair is resolved in the current numeric
code. If both edges meet one left row, the code is returned unchanged;
otherwise one fixed-label binary chord is inserted.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuOrderedNumericStep := natBitEncoding
abbrev NN_booleanCSPCaiFuOrderedNumericStep := prodBitEncoding N_booleanCSPCaiFuOrderedNumericStep N_booleanCSPCaiFuOrderedNumericStep
abbrev BooleanCSPCaiFuOrderedNumericStep.NNN := prodBitEncoding N_booleanCSPCaiFuOrderedNumericStep NN_booleanCSPCaiFuOrderedNumericStep
open BooleanCSPCaiFuOrderedNumericStep
abbrev Input_booleanCSPCaiFuOrderedNumericStep := prodBitEncoding numericCodeBitEncoding NNN
private abbrev Control := pairChordRowControlsBitEncoding

/-- Standard-TM2 one-sector client for the framed-list fold.
The branch is decided from the current physical left-row IDs. -/
noncomputable def caiFuOrderedNumericStepProgram
    (binaryLabel : ℕ) :
    Program (NumericCode × (ℕ × (ℕ × ℕ))) NumericCode
      Input_booleanCSPCaiFuOrderedNumericStep numericCodeBitEncoding := by
  let code : Program _ NumericCode Input_booleanCSPCaiFuOrderedNumericStep numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding NNN
  let controls := caiFuNumericAdjacentControlsProgram
  let firstRow : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericStep N_booleanCSPCaiFuOrderedNumericStep :=
    (projectFirst N_booleanCSPCaiFuOrderedNumericStep (prodBitEncoding N_booleanCSPCaiFuOrderedNumericStep (prodBitEncoding N_booleanCSPCaiFuOrderedNumericStep N_booleanCSPCaiFuOrderedNumericStep))).comp
      controls
  let tail₁ : Program _ (ℕ × (ℕ × ℕ)) Input_booleanCSPCaiFuOrderedNumericStep
      (prodBitEncoding N_booleanCSPCaiFuOrderedNumericStep (prodBitEncoding N_booleanCSPCaiFuOrderedNumericStep N_booleanCSPCaiFuOrderedNumericStep)) :=
    (projectSecond N_booleanCSPCaiFuOrderedNumericStep (prodBitEncoding N_booleanCSPCaiFuOrderedNumericStep (prodBitEncoding N_booleanCSPCaiFuOrderedNumericStep N_booleanCSPCaiFuOrderedNumericStep))).comp
      controls
  let tail₂ : Program _ (ℕ × ℕ) Input_booleanCSPCaiFuOrderedNumericStep NN_booleanCSPCaiFuOrderedNumericStep :=
    (projectSecond N_booleanCSPCaiFuOrderedNumericStep NN_booleanCSPCaiFuOrderedNumericStep).comp tail₁
  let secondRow : Program _ ℕ Input_booleanCSPCaiFuOrderedNumericStep N_booleanCSPCaiFuOrderedNumericStep :=
    (projectFirst N_booleanCSPCaiFuOrderedNumericStep N_booleanCSPCaiFuOrderedNumericStep).comp tail₂
  let same : Program _ Bool Input_booleanCSPCaiFuOrderedNumericStep boolBitEncoding :=
    equal.comp (firstRow.fanout secondRow)
  let edited : Program _ NumericCode Input_booleanCSPCaiFuOrderedNumericStep numericCodeBitEncoding :=
    (caiFuNumericPairChordProgram binaryLabel).comp
      (code.fanout controls)
  exact (selectByBool numericCodeBitEncoding).comp
    (same.fanout (code.fanout edited))

/-- The numeric step program inserts the chord for one entry. -/
@[simp] theorem caiFuOrderedNumericStepProgram_run
    (binaryLabel : ℕ) (code : NumericCode)
    (row first second : ℕ) :
    (caiFuOrderedNumericStepProgram binaryLabel).run
      (code, (row, (first, second))) =
      let controls := caiFuNumericAdjacentControlsProgram.run
        (code, (row, (first, second)))
      if controls.1 = controls.2.2.1 then code
      else (caiFuNumericPairChordProgram binaryLabel).run
        (code, controls) := by
  simp [caiFuOrderedNumericStepProgram]

/-- On an exact typed RawCode, the numeric control reader's row
addresses are the unique left sites of the selected two right ports,
whether or not they coincide. -/
theorem caiFuNumericAdjacentControlsProgram_leftRows
    (base : RawCode)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (selected : Fin base.right.length)
    (first second : Fin (base.right.get selected).ports.length) :
    let controls := caiFuNumericAdjacentControlsProgram.run
      (base.toNumeric, (selected.val, (first.val, second.val)))
    controls.1 =
      (caiFuLeftSiteOfRight base hleft ⟨selected, first⟩).1.val ∧
    controls.2.2.1 =
      (caiFuLeftSiteOfRight base hleft ⟨selected, second⟩).1.val := by
  let firstLeft := caiFuLeftSiteOfRight base hleft
    (⟨selected, first⟩ : RowPort base.right)
  let secondLeft := caiFuLeftSiteOfRight base hleft
    (⟨selected, second⟩ : RowPort base.right)
  have hchosen :
      (base.right.map Row.toNumeric)[selected.val]?.getD (0, []) =
        (base.right.get selected).toNumeric := by
    simp [List.getElem?_map,
      List.getElem?_eq_getElem selected.isLt]
  have hfirstEdge :
      ((base.right.get selected).toNumeric).2[first.val]?.getD 0 =
        (edgeAt base.right ⟨selected, first⟩).val := by
    simp [Row.toNumeric, edgeAt, List.getElem?_map,
      List.getElem?_eq_getElem first.isLt]
  have hsecondEdge :
      ((base.right.get selected).toNumeric).2[second.val]?.getD 0 =
        (edgeAt base.right ⟨selected, second⟩).val := by
    simp [Row.toNumeric, edgeAt, List.getElem?_map,
      List.getElem?_eq_getElem second.isLt]
  have hfirstLookup : numericPortLookup
      (edgeAt base.right ⟨selected, first⟩).val
      (numericPortTable (base.left.map Row.toNumeric)) =
      ((edgeAt base.right ⟨selected, first⟩).val,
        (firstLeft.1.val, firstLeft.2.val)) := by
    simpa only [firstLeft,
      caiFuLeftSiteOfRight_edge base hleft
        (⟨selected, first⟩ : RowPort base.right)] using
      (numericPortLookup_rawRows base.left hleft firstLeft)
  have hsecondLookup : numericPortLookup
      (edgeAt base.right ⟨selected, second⟩).val
      (numericPortTable (base.left.map Row.toNumeric)) =
      ((edgeAt base.right ⟨selected, second⟩).val,
        (secondLeft.1.val, secondLeft.2.val)) := by
    simpa only [secondLeft,
      caiFuLeftSiteOfRight_edge base hleft
        (⟨selected, second⟩ : RowPort base.right)] using
      (numericPortLookup_rawRows base.left hleft secondLeft)
  rw [caiFuNumericAdjacentControlsProgram_run]
  dsimp only
  simp only [RawCode.toNumeric, hchosen, hfirstEdge,
    hsecondEdge, hfirstLookup, hsecondLookup]
  exact ⟨rfl, rfl⟩

/-- A sector whose two edges meet one left row is an exact no-op in
the total numeric client; no binary chord is charged. -/
theorem caiFuOrderedNumericStepProgram_sameRow
    (binaryLabel : ℕ)
    (input : RawCode)
    (hleft : ∀ edge : Fin input.edgeCount,
      (sidePorts input.left).count edge = 1)
    (selected : Fin input.right.length)
    (first second : Fin (input.right.get selected).ports.length)
    (hsame :
      (caiFuLeftSiteOfRight input hleft ⟨selected, first⟩).1 =
      (caiFuLeftSiteOfRight input hleft ⟨selected, second⟩).1) :
    (caiFuOrderedNumericStepProgram binaryLabel).run
      (input.toNumeric,
        (selected.val, (first.val, second.val))) =
      input.toNumeric := by
  have hrows := caiFuNumericAdjacentControlsProgram_leftRows
    input hleft selected first second
  have hval := congrArg Fin.val hsame
  rw [caiFuOrderedNumericStepProgram_run]
  dsimp only at hrows ⊢
  rw [hrows.1, hrows.2]
  exact ite_eq_left hval

/-- On two distinct incident left rows the total numeric client
agrees exactly with the certified physical pair-chord code.
The first insertion uses the cyclic predecessor left corner. -/
theorem caiFuOrderedNumericStepProgram_differentRows
    (binaryLabel : ℕ)
    (input : RawCode)
    (hleft : ∀ edge : Fin input.edgeCount,
      (sidePorts input.left).count edge = 1)
    (selected : Fin input.right.length)
    (first second : Fin (input.right.get selected).ports.length)
    (hdifferent :
      (caiFuLeftSiteOfRight input hleft ⟨selected, first⟩).1 ≠
      (caiFuLeftSiteOfRight input hleft ⟨selected, second⟩).1) :
    (caiFuOrderedNumericStepProgram binaryLabel).run
      (input.toNumeric,
        (selected.val, (first.val, second.val))) =
      (caiFuDoubleOnePairChordCode input
        (caiFuAdjacentPairChordSites input hleft
          ⟨selected, first⟩ ⟨selected, second⟩ hdifferent)
        binaryLabel).toNumeric := by
  let sites := caiFuAdjacentPairChordSites input hleft
    ⟨selected, first⟩ ⟨selected, second⟩ hdifferent
  have hcontrol :=
    (caiFuNumericAdjacentControlsProgram_toNumeric
      input selected.val first.val second.val).trans
      (caiFuAdjacentPairChordControlsProgram_exact
        input hleft selected first second hdifferent)
  have hne : sites.firstRow.val ≠ sites.secondRow.val := by
    intro heq
    exact sites.differentRows (Fin.ext heq)
  rw [caiFuOrderedNumericStepProgram_run]
  dsimp only at hcontrol ⊢
  rw [hcontrol]
  change (if sites.firstRow.val = sites.secondRow.val then
      input.toNumeric
    else (caiFuNumericPairChordProgram binaryLabel).run
      (input.toNumeric,
        (sites.firstRow.val,
          (sites.firstPort.val,
            (sites.secondRow.val, sites.secondPort.val))))) = _
  rw [ite_eq_right hne]
  rw [caiFuNumericPairChordProgram_toNumeric]
  exact caiFuDoubleOnePairChordNumericProgram_exact
    input sites binaryLabel

end SymPlGH.Bridge
