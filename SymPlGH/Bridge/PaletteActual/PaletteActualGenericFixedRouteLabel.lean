module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedAdjacentLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthAdjacentRouteProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceIdentityTrace

/-!
# Chosen labels for any fixed actual two-wire crossing route

This neutral physical route certificate applies equally to the direct
weighted crossing and its fixed projective reciprocal. The exact
adjacent-code writer, capped fold and chosen palette-label row all use
the same source word; no matrix identity or palette-label search is
needed for this geometric/encoding statement.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

private def castChosen
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (chosen : ChosenActualFixedWidthOperator palette first) :
    ChosenActualFixedWidthOperator palette second :=
  h ▸ chosen

private theorem castChosen_asAnyWidth
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (chosen : ChosenActualFixedWidthOperator palette first) :
    (castChosen h chosen).actual.asAnyWidth =
      chosen.actual.asAnyWidth := by
  cases h
  rfl

private theorem castChosen_labelWords
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (chosen : ChosenActualFixedWidthOperator palette first) :
    (castChosen h chosen).labelWords = chosen.labelWords := by
  cases h
  rfl

private theorem retypeActual_asAnyWidth
    {palette : Palette F d}
    (operator : ActualPaletteAnyWidthOperator palette)
    {width : ℕ} (hwidth : operator.val.1 = width) :
    (operator.retype hwidth).asAnyWidth = operator := by
  rcases operator with ⟨⟨actualWidth, gadget⟩, hactual⟩
  change actualWidth = width at hwidth
  cases hwidth
  rfl

/-- The generated fixed-width code at a valid slot keeps the fixed
chosen crossing's label stream. -/
theorem exists_chosenCanonicalAdjacent_of_local
    {palette : Palette F d}
    (crossing : ChosenActualFixedWidthOperator palette 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (index : Fin n) :
    ∃ adjacent : ChosenActualFixedWidthOperator palette (n + 1),
      adjacent.actual.asAnyWidth =
        (actualAdjacentCanonicalCode palette signatureEncoding n
          index crossing.actual.val crossing.actual.property).asAnyWidth ∧
      adjacent.labelWords = crossing.labelWords := by
  let right := n - (index.val + 1)
  obtain ⟨chosen, hrun, hwords⟩ :=
    exists_chosenAdjacentCrossing crossing signatureEncoding
      index.val right
  have hwidth : (index.val + 2) + right = n + 1 := by
    dsimp [right]
    have := index.isLt
    omega
  let adjacent := castChosen hwidth chosen
  refine ⟨adjacent, ?_, ?_⟩
  · rw [castChosen_asAnyWidth, ← hrun]
    unfold actualAdjacentCanonicalCode
    exact (retypeActual_asAnyWidth _ _).symm
  · rw [castChosen_labelWords]
    exact hwords

/-- The chosen adjacent crossing built from a local two-wire crossing. -/
noncomputable def chosenCanonicalAdjacentOfLocal
    {palette : Palette F d}
    (crossing : ChosenActualFixedWidthOperator palette 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (index : Fin n) :
    ChosenActualFixedWidthOperator palette (n + 1) :=
  Classical.choose (exists_chosenCanonicalAdjacent_of_local
    crossing signatureEncoding n index)

/-- The chosen adjacent operator built from a local crossing is the canonical adjacent operator. -/
theorem chosenCanonicalAdjacentOfLocal_actual
    {palette : Palette F d}
    (crossing : ChosenActualFixedWidthOperator palette 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (index : Fin n) :
    (chosenCanonicalAdjacentOfLocal crossing signatureEncoding
      n index).actual.asAnyWidth =
      (actualAdjacentCanonicalCode palette signatureEncoding n
        index crossing.actual.val crossing.actual.property).asAnyWidth :=
  (Classical.choose_spec (exists_chosenCanonicalAdjacent_of_local
    crossing signatureEncoding n index)).1

/-- The chosen adjacent operator carries the label words of the crossing. -/
theorem chosenCanonicalAdjacentOfLocal_labelWords
    {palette : Palette F d}
    (crossing : ChosenActualFixedWidthOperator palette 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (index : Fin n) :
    (chosenCanonicalAdjacentOfLocal crossing signatureEncoding
      n index).labelWords = crossing.labelWords :=
  (Classical.choose_spec (exists_chosenCanonicalAdjacent_of_local
    crossing signatureEncoding n index)).2

/-- The chosen canonical route word built from a local two-wire crossing. -/
noncomputable def chosenCanonicalWordOfLocal
    {palette : Palette F d}
    (crossing : ChosenActualFixedWidthOperator palette 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (word : List (Fin n)) :
    List (ChosenActualFixedWidthOperator palette (n + 1)) :=
  word.map (chosenCanonicalAdjacentOfLocal crossing
    signatureEncoding n)

/-- The chosen word built from a local crossing consists of the canonical adjacent operators. -/
theorem chosenCanonicalWordOfLocal_actual
    {palette : Palette F d}
    (crossing : ChosenActualFixedWidthOperator palette 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (word : List (Fin n)) :
    (chosenCanonicalWordOfLocal crossing signatureEncoding n word).map
        (fun chosen => chosen.actual.asAnyWidth) =
      (actualAdjacentCanonicalCodes palette signatureEncoding n
        word crossing.actual.val crossing.actual.property).map
          ActualPaletteFixedWidthOperator.asAnyWidth := by
  simp only [chosenCanonicalWordOfLocal,
    actualAdjacentCanonicalCodes, List.map_map]
  congr 1
  funext index
  exact chosenCanonicalAdjacentOfLocal_actual crossing
    signatureEncoding n index

/-- Each letter of the chosen word carries the label words of the crossing. -/
theorem chosenCanonicalWordOfLocal_labelWords
    {palette : Palette F d}
    (crossing : ChosenActualFixedWidthOperator palette 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (word : List (Fin n)) :
    (chosenCanonicalWordOfLocal crossing signatureEncoding n word).map
        ChosenActualFixedWidthOperator.labelWords =
      List.replicate word.length crossing.labelWords := by
  simp only [chosenCanonicalWordOfLocal, List.map_map]
  rw [List.map_eq_replicate_iff]
  intro index hindex
  exact chosenCanonicalAdjacentOfLocal_labelWords crossing
    signatureEncoding n index

/-- A sufficient source-paid cap makes the physical route output the
word carrying the chosen labels of its fixed local crossing. -/
theorem exists_chosenAdjacentRoute_of_local_cap
    {palette : Palette F d}
    (crossing : ChosenActualFixedWidthOperator palette 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n localBudget cap : ℕ)
    (word : List (Fin n))
    (hlocal : crossing.actual.val.itemCount ≤ localBudget)
    (hcap : actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget) word.length ≤ cap) :
    ∃ chosen : ChosenActualFixedWidthOperator palette (n + 1),
      (actualAdjacentRouteProgram palette signatureEncoding).run
          (((n + 1, crossing.actual.asAnyWidth),
            word.map Fin.val), cap) =
        (cap, chosen.actual.asAnyWidth) ∧
      chosen.labelWords =
        (List.replicate word.length crossing.labelWords).flatten := by
  let initial : ChosenActualFixedWidthOperator palette (n + 1) := {
    actual := actualPaletteFixedWidthIdentity palette (n + 1)
    certificate := PaletteFlagGadget.identity palette (n + 1)
    standard := PaletteFlagGadget.identity_isStandard palette (n + 1) }
  let entries := chosenCanonicalWordOfLocal crossing
    signatureEncoding n word
  let chosen := initial.word entries
  have hentriesRun : entries.map
      (fun entry => entry.actual.asAnyWidth) =
      (actualAdjacentCanonicalCodes palette signatureEncoding n
        word crossing.actual.val crossing.actual.property).map
          ActualPaletteFixedWidthOperator.asAnyWidth :=
    chosenCanonicalWordOfLocal_actual crossing signatureEncoding n word
  have hentryBudget : ∀ entry ∈ entries,
      entry.actual.val.itemCount ≤ 4 * (n + 1) + localBudget := by
    intro entry hentry
    have hmem : entry.actual.asAnyWidth ∈
        entries.map (fun entry => entry.actual.asAnyWidth) :=
      List.mem_map.mpr ⟨entry, hentry, rfl⟩
    rw [hentriesRun] at hmem
    obtain ⟨code, hcode, hmatch⟩ := List.mem_map.mp hmem
    have hbudget := actualAdjacentCanonicalCodes_itemCount_le
      palette signatureEncoding n localBudget word crossing.actual.val
      crossing.actual.property hlocal code hcode
    have hcount := congrArg
      (fun operator : ActualPaletteAnyWidthOperator palette =>
        operator.val.2.itemCount) hmatch
    change code.val.itemCount = entry.actual.val.itemCount at hcount
    omega
  have hinitial : initial.actual.val.itemCount ≤ 4 * (n + 1) := by
    exact (OrderedGadget.identity_itemCount F d (n + 1)).le
  have hprefix : ∀ consumed remaining,
      entries.map (fun entry => entry.actual.asAnyWidth) =
        consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding).size
          (stateAfter
            (actualPaletteAnyWidthWordStepProgram palette
              signatureEncoding).run initial.actual.asAnyWidth
              consumed) ≤ cap := by
    intro consumed remaining hsplit
    let fixedEntries := entries.map ChosenActualFixedWidthOperator.actual
    have hfixed : ∀ entry ∈ fixedEntries,
        entry.val.itemCount ≤ 4 * (n + 1) + localBudget := by
      intro entry hentry
      obtain ⟨chosenEntry, hchosen, rfl⟩ := List.mem_map.mp hentry
      exact hentryBudget chosenEntry hchosen
    have hcovered := actualPaletteWordPrefixCap_covers
      palette signatureEncoding (n + 1) (4 * (n + 1))
      (4 * (n + 1) + localBudget) initial.actual fixedEntries
      hinitial hfixed consumed remaining (by
        simpa only [fixedEntries, List.map_map, Function.comp_def] using
          hsplit)
    have hlength : fixedEntries.length = word.length := by
      simp [fixedEntries, entries, chosenCanonicalWordOfLocal]
    rw [hlength] at hcovered
    exact hcovered.trans hcap
  have hfold := actualPaletteAnyWidthWordCappedFoldProgram_run_of_prefixBound
    palette signatureEncoding cap initial.actual.asAnyWidth
    (entries.map fun entry => entry.actual.asAnyWidth) hprefix
  have hword := ChosenActualFixedWidthOperator.word_actual
    signatureEncoding initial entries
  have hlabels := ChosenActualFixedWidthOperator.word_labelWords
    initial entries
  refine ⟨chosen, ?_, ?_⟩
  · rw [actualAdjacentRouteProgram_run]
    change (actualPaletteAnyWidthWordCappedFoldProgram palette
      signatureEncoding).run
        ((cap, (actualPaletteAnyWidthIdentityProgramRawBacked palette
          signatureEncoding).run (n + 1)),
          (actualAdjacentCodeWriterProgram palette
            signatureEncoding).run
              ((n + 1, actualTwoWireCrossingAsAnyWidth
                crossing.actual.val crossing.actual.property),
                word.map Fin.val)) = _
    rw [actualAdjacentCodeWriterProgram_run_fin_word,
      ← hentriesRun]
    rw [actualPaletteFixedWidthIdentity_program]
    rw [hfold, foldWords_eq_stateAfter]
    exact congrArg (fun actual => (cap, actual)) hword.symm
  · rw [hlabels]
    have hinit : initial.labelWords = [] :=
      paletteIdentity_labelWords_empty palette (n + 1)
    rw [hinit, List.nil_append]
    rw [chosenCanonicalWordOfLocal_labelWords crossing
      signatureEncoding n word]

end SymPlGH.Bridge
