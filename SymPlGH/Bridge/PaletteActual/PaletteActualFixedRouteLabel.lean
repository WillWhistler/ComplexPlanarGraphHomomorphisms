module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedAdjacentLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthAdjacentRouteProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceIdentityTrace

/-!
# Fixed chosen labels for a physical adjacent route

Every generated adjacent letter contains one fixed crossing and only
identity padding. This file retypes those chosen certificates to the
route's common width and aligns them with the exact canonical code row
written by the standard TM2.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

private def retypeChosen
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (chosen : ChosenActualFixedWidthOperator palette first) :
    ChosenActualFixedWidthOperator palette second :=
  h ▸ chosen

private theorem retypeChosen_asAnyWidth
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (chosen : ChosenActualFixedWidthOperator palette first) :
    (retypeChosen h chosen).actual.asAnyWidth =
      chosen.actual.asAnyWidth := by
  cases h
  rfl

private theorem retypeChosen_labelWords
    {palette : Palette F d} {first second : ℕ}
    (h : first = second)
    (chosen : ChosenActualFixedWidthOperator palette first) :
    (retypeChosen h chosen).labelWords = chosen.labelWords := by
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

/-- Every canonical actual adjacent code has a chosen standard palette
certificate with exactly the fixed crossing's label stream. -/
theorem FixedActualCSPRoutingResources.exists_chosenCanonicalAdjacent
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (index : Fin n) :
    ∃ adjacent : ChosenActualFixedWidthOperator palette (n + 1),
      adjacent.actual.asAnyWidth =
        (actualAdjacentCanonicalCode palette signatureEncoding n
          index R.crossing.val R.crossing.property).asAnyWidth ∧
      adjacent.labelWords = R.chosenCrossing.labelWords := by
  let right := n - (index.val + 1)
  obtain ⟨chosen, hrun, hwords⟩ :=
    R.exists_chosenAdjacentCrossing signatureEncoding index.val right
  have hwidth : (index.val + 2) + right = n + 1 := by
    dsimp [right]
    have := index.isLt
    omega
  let adjacent := retypeChosen hwidth chosen
  refine ⟨adjacent, ?_, ?_⟩
  · rw [retypeChosen_asAnyWidth, ← hrun]
    unfold actualAdjacentCanonicalCode
    exact (retypeActual_asAnyWidth _ _).symm
  · rw [retypeChosen_labelWords]
    exact hwords

/-- One fixed choice of the checked canonical adjacent certificate at
each input slot. Its labels depend only on the fixed crossing, even
though its physical identity padding depends on the slot and width. -/
noncomputable def FixedActualCSPRoutingResources.chosenCanonicalAdjacent
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (index : Fin n) :
    ChosenActualFixedWidthOperator palette (n + 1) :=
  Classical.choose (R.exists_chosenCanonicalAdjacent
    signatureEncoding n index)

/-- The chosen canonical adjacent operator has the canonical adjacent code as its actual operator. -/
theorem FixedActualCSPRoutingResources.chosenCanonicalAdjacent_actual
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (index : Fin n) :
    (R.chosenCanonicalAdjacent signatureEncoding n index).actual.asAnyWidth =
      (actualAdjacentCanonicalCode palette signatureEncoding n
        index R.crossing.val R.crossing.property).asAnyWidth :=
  (Classical.choose_spec (R.exists_chosenCanonicalAdjacent
    signatureEncoding n index)).1

/-- Every chosen canonical adjacent operator has the label words of the chosen crossing. -/
theorem FixedActualCSPRoutingResources.chosenCanonicalAdjacent_labelWords
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (index : Fin n) :
    (R.chosenCanonicalAdjacent signatureEncoding n index).labelWords =
      R.chosenCrossing.labelWords :=
  (Classical.choose_spec (R.exists_chosenCanonicalAdjacent
    signatureEncoding n index)).2

/-- The chosen labels of the canonical adjacent route word. -/
noncomputable def FixedActualCSPRoutingResources.chosenCanonicalWord
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (word : List (Fin n)) :
    List (ChosenActualFixedWidthOperator palette (n + 1)) :=
  word.map (R.chosenCanonicalAdjacent signatureEncoding n)

/-- The actual operators of the chosen canonical word are those of the canonical word. -/
theorem FixedActualCSPRoutingResources.chosenCanonicalWord_actual
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (word : List (Fin n)) :
    (R.chosenCanonicalWord signatureEncoding n word).map
        (fun chosen => chosen.actual.asAnyWidth) =
      (actualAdjacentCanonicalCodes palette signatureEncoding n
        word R.crossing.val R.crossing.property).map
          ActualPaletteFixedWidthOperator.asAnyWidth := by
  simp only [FixedActualCSPRoutingResources.chosenCanonicalWord,
    actualAdjacentCanonicalCodes, List.map_map]
  congr 1
  funext index
  exact R.chosenCanonicalAdjacent_actual signatureEncoding n index

/-- The label words of the operators chosen for a word are `word.length` copies of the label words
    of the chosen crossing. -/
theorem FixedActualCSPRoutingResources.chosenCanonicalWord_labelWords
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (word : List (Fin n)) :
    (R.chosenCanonicalWord signatureEncoding n word).map
        ChosenActualFixedWidthOperator.labelWords =
      List.replicate word.length R.chosenCrossing.labelWords := by
  simp only [FixedActualCSPRoutingResources.chosenCanonicalWord,
    List.map_map]
  rw [List.map_eq_replicate_iff]
  intro index hindex
  exact R.chosenCanonicalAdjacent_labelWords signatureEncoding n index

/-- At a source-paid cap, the actual adjacent-route TM2 outputs the
very physical word carrying the canonical chosen crossing labels.
The label stream is one fixed block per literal adjacent generator. -/
theorem FixedActualCSPRoutingResources.exists_chosenAdjacentRoute_of_cap
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n localBudget cap : ℕ)
    (word : List (Fin n))
    (hlocal : R.crossing.val.itemCount ≤ localBudget)
    (hcap : actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget) word.length ≤ cap) :
    ∃ chosen : ChosenActualFixedWidthOperator palette (n + 1),
      (actualAdjacentRouteProgram palette signatureEncoding).run
          (((n + 1, R.crossing.asAnyWidth), word.map Fin.val), cap) =
        (cap, chosen.actual.asAnyWidth) ∧
      chosen.labelWords =
        (List.replicate word.length R.chosenCrossing.labelWords).flatten := by
  let initial : ChosenActualFixedWidthOperator palette (n + 1) := {
    actual := actualPaletteFixedWidthIdentity palette (n + 1)
    certificate := PaletteFlagGadget.identity palette (n + 1)
    standard := PaletteFlagGadget.identity_isStandard palette (n + 1) }
  let entries := R.chosenCanonicalWord signatureEncoding n word
  let chosen := initial.word entries
  have hentriesRun : entries.map
      (fun entry => entry.actual.asAnyWidth) =
      (actualAdjacentCanonicalCodes palette signatureEncoding n
        word R.crossing.val R.crossing.property).map
          ActualPaletteFixedWidthOperator.asAnyWidth :=
    R.chosenCanonicalWord_actual signatureEncoding n word
  have hentryBudget : ∀ entry ∈ entries,
      entry.actual.val.itemCount ≤ 4 * (n + 1) + localBudget := by
    intro entry hentry
    have hmem : entry.actual.asAnyWidth ∈
        entries.map (fun entry => entry.actual.asAnyWidth) :=
      List.mem_map.mpr ⟨entry, hentry, rfl⟩
    rw [hentriesRun] at hmem
    obtain ⟨code, hcode, hmatch⟩ := List.mem_map.mp hmem
    have hbudget := actualAdjacentCanonicalCodes_itemCount_le
      palette signatureEncoding n localBudget word R.crossing.val
      R.crossing.property hlocal code hcode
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
      simp [fixedEntries, entries,
        FixedActualCSPRoutingResources.chosenCanonicalWord]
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
                R.crossing.val R.crossing.property), word.map Fin.val)) = _
    rw [actualAdjacentCodeWriterProgram_run_fin_word,
      ← hentriesRun]
    rw [actualPaletteFixedWidthIdentity_program]
    rw [hfold, foldWords_eq_stateAfter]
    exact congrArg (fun actual => (cap, actual)) hword.symm
  · rw [hlabels]
    have hinit : initial.labelWords = [] :=
      paletteIdentity_labelWords_empty palette (n + 1)
    rw [hinit, List.nil_append]
    rw [R.chosenCanonicalWord_labelWords signatureEncoding n word]

end SymPlGH.Bridge
