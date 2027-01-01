module

public import SymPlGH.Bridge.MatchingMaskedPfaffianProgram
public import SymPlGH.Algorithm.Pfaffian.PresentedFieldZeroTestProgram
public import SymPlGH.Complexity.Structured.FramedListSet

/-!
# One certified Pfaffian self-reduction deletion step

The standard TM2 sets one physical keep bit to false, evaluates the
corresponding masked Pfaffian, and keeps the deletion exactly when that
value is nonzero. The proof-carrying matching request is preserved.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

abbrev MatchingPruneStepProgram.bitsEncoding :=
  listBitEncoding boolBitEncoding
open MatchingPruneStepProgram
noncomputable abbrev MatchingPruneStepProgram.stateEncoding
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :=
  prodBitEncoding
    (validEvenMatchingRequestEncoding P degrees)
    bitsEncoding

/-- One self-reduction step: delete an edge unless the Pfaffian becomes zero. -/
noncomputable def matchingPruneStep
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (state : ValidEvenMatchingRequest P degrees × List Bool)
    (index : ℕ) :
    ValidEvenMatchingRequest P degrees × List Bool :=
  let candidate := state.2.set index false
  (state.1,
    if (presentedFieldIsZeroProgram P).run
        ((validEvenMatchingMaskedPfaffianProgram
          P degrees).run (state.1, candidate))
      then state.2 else candidate)

/-- A prune step at `index` clears that mask entry when the masked Pfaffian query with the entry
    cleared is nonzero, and otherwise leaves the state unchanged. -/
theorem matchingPruneStep_eq_query
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (state : ValidEvenMatchingRequest P degrees × List Bool)
    (index : ℕ) :
    matchingPruneStep P degrees state index =
      (state.1,
        if (validEvenMatchingMaskedPfaffianProgram
            P degrees).run
              (state.1, state.2.set index false) = 0
        then state.2 else state.2.set index false) := by
  let value := (validEvenMatchingMaskedPfaffianProgram
    P degrees).run (state.1, state.2.set index false)
  by_cases hvalue : value = 0
  · have hbit : (presentedFieldIsZeroProgram P).run value = true :=
      (presentedFieldIsZeroProgram_run_iff P value).mpr hvalue
    change (state.1,
      if (presentedFieldIsZeroProgram P).run value
      then state.2 else state.2.set index false) = _
    rw [hbit]
    simp [value, hvalue]
  · have hbit : (presentedFieldIsZeroProgram P).run value = false := by
      cases h : (presentedFieldIsZeroProgram P).run value with
      | false => rfl
      | true =>
          exact False.elim
            (hvalue ((presentedFieldIsZeroProgram_run_iff
              P value).mp h))
    change (state.1,
      if (presentedFieldIsZeroProgram P).run value
      then state.2 else state.2.set index false) = _
    rw [hbit]
    simp [value, hvalue]

/-- The exact standard TM2 step on the physically framed state word. -/
noncomputable def matchingPruneStepProgram
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :
    Program
      ((ValidEvenMatchingRequest P degrees × List Bool) × ℕ)
      (ValidEvenMatchingRequest P degrees × List Bool)
      (prodBitEncoding (stateEncoding P degrees)
        natBitEncoding)
      (stateEncoding P degrees) := by
  let I := prodBitEncoding (stateEncoding P degrees)
    natBitEncoding
  let state : Program _ _ I
      (stateEncoding P degrees) :=
    projectFirst (stateEncoding P degrees)
      natBitEncoding
  let index : Program _ _ I natBitEncoding :=
    projectSecond (stateEncoding P degrees)
      natBitEncoding
  let request : Program _ _ I
      (validEvenMatchingRequestEncoding P degrees) :=
    (projectFirst
      (validEvenMatchingRequestEncoding P degrees)
      bitsEncoding).comp state
  let bits : Program _ _ I bitsEncoding :=
    (projectSecond
      (validEvenMatchingRequestEncoding P degrees)
      bitsEncoding).comp state
  let no : Program _ _ I boolBitEncoding :=
    constant I boolBitEncoding false
  let candidate : Program _ _ I bitsEncoding :=
    (setFramedList boolBitEncoding).comp
      ((index.fanout no).fanout bits)
  let query : Program _ _ I P.bitEncoding :=
    (validEvenMatchingMaskedPfaffianProgram
      P degrees).comp
        (request.fanout candidate)
  let isZero : Program _ _ I boolBitEncoding :=
    (presentedFieldIsZeroProgram P).comp query
  let chosen : Program _ _ I bitsEncoding :=
    (selectByBool bitsEncoding).comp
      (isZero.fanout (bits.fanout candidate))
  exact (request.fanout chosen).transport
    (fun input =>
      matchingPruneStep P degrees input.1 input.2)
    (by
      rintro ⟨⟨requestValue, bitsValue⟩, indexValue⟩
      simp [matchingPruneStep, state, index,
        request, bits, no, candidate,
        query, isZero, chosen]
      rfl)

/-- The prune step program performs one prune step. -/
@[simp] theorem matchingPruneStepProgram_run
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (state : ValidEvenMatchingRequest P degrees × List Bool)
    (index : ℕ) :
    (matchingPruneStepProgram P degrees).run
      (state, index) =
      matchingPruneStep P degrees state index := rfl

end SymPlGH.Bridge
