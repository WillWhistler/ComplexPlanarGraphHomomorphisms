module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedRouteLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedInverseRouteLabel
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Source-paid fixed palette label blocks for permutation routes

Each physical adjacent generator carries the same fixed local
`(shore,index)` word list. A framed natural-index word therefore pays
for one copy of that fixed block per literal crossing. The resulting
standard TM2 is shared by direct and reversed projective reciprocal
routes; reversal changes the order of equal blocks, not their count.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- Write one fixed palette-label block for each physical index. -/
noncomputable def fixedLabelBlockWordProgram
    (block : List (List Bool)) :
    Program (List ℕ) (List (List Bool))
      (listBitEncoding natBitEncoding)
      (listBitEncoding bitstringEncoding) :=
  (flattenFramedList bitstringEncoding).comp
    (mapFramedList (constant natBitEncoding
      (listBitEncoding bitstringEncoding) block))

/-- The label block word program concatenates one copy of the block for each index. -/
@[simp] theorem fixedLabelBlockWordProgram_run
    (block : List (List Bool)) (indices : List ℕ) :
    (fixedLabelBlockWordProgram block).run indices =
      (List.replicate indices.length block).flatten := by
  change (indices.map fun _ => block).flatten = _
  induction indices with
  | nil => rfl
  | cons index rest ih =>
      simp only [List.map_cons, List.flatten_cons,
        List.length_cons, List.replicate_succ]
      rw [ih]

/-- The canonical finite-table adjacent word is computed by
a standard TM2. Its natural-index projection feeds the fixed-block
label printer without an additional witness or route search. -/
noncomputable def fixedPermutationTableLabelWordsProgram
    (block : List (List Bool)) :
    Program FinitePermutationTable (List (List Bool))
      finitePermutationTableBitEncoding
      (listBitEncoding bitstringEncoding) := by
  let dependent := adjacentTableWordProgram
  let natural := adjacentWordAsNaturalListProgram.comp dependent
  let indices := (projectSecond natBitEncoding
    (listBitEncoding natBitEncoding)).comp natural
  exact (fixedLabelBlockWordProgram block).comp indices

/-- The permutation table label words program concatenates one copy of the block for each letter of
    the adjacent word of the table. -/
@[simp] theorem fixedPermutationTableLabelWordsProgram_run
    (block : List (List Bool))
    (n : ℕ) (table : Fin (n + 1) → Fin (n + 1)) :
    (fixedPermutationTableLabelWordsProgram block).run
        ⟨n, table⟩ =
      (List.replicate (adjacentWordOfTable n table).length block).flatten := by
  change (fixedLabelBlockWordProgram block).run
    ((adjacentWordOfTable n table).map Fin.val) = _
  simp

/-- The direct-route label stream is printed from the bare public
finite table using only the fixed chosen crossing certificate. -/
noncomputable def FixedActualCSPRoutingResources.directRouteLabelWordsProgram
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L) :
    Program FinitePermutationTable (List (List Bool))
      finitePermutationTableBitEncoding
      (listBitEncoding bitstringEncoding) :=
  fixedPermutationTableLabelWordsProgram R.chosenCrossing.labelWords

/-- The direct route label words program repeats the direct block once per letter of the adjacent
    word. -/
@[simp] theorem FixedActualCSPRoutingResources.directRouteLabelWordsProgram_run
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (n : ℕ) (table : Fin (n + 1) → Fin (n + 1)) :
    (R.directRouteLabelWordsProgram).run ⟨n, table⟩ =
      (List.replicate (adjacentWordOfTable n table).length
        R.chosenCrossing.labelWords).flatten := by
  simp [FixedActualCSPRoutingResources.directRouteLabelWordsProgram]

/-- The reciprocal route's public table prints one fixed inverse
crossing label block per literal adjacent swap. -/
noncomputable def FixedActualCSPRoutingResources.inverseRouteLabelWordsProgram
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L) :
    Program FinitePermutationTable (List (List Bool))
      finitePermutationTableBitEncoding
      (listBitEncoding bitstringEncoding) :=
  fixedPermutationTableLabelWordsProgram
    R.chosenInverseCrossing.labelWords

/-- The inverse route label words program repeats the inverse block once per letter of the adjacent
    word. -/
@[simp] theorem FixedActualCSPRoutingResources.inverseRouteLabelWordsProgram_run
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (n : ℕ) (table : Fin (n + 1) → Fin (n + 1)) :
    (R.inverseRouteLabelWordsProgram).run ⟨n, table⟩ =
      (List.replicate (adjacentWordOfTable n table).length
        R.chosenInverseCrossing.labelWords).flatten := by
  simp [FixedActualCSPRoutingResources.inverseRouteLabelWordsProgram]

/-- The source-paid label program matches the chosen certificate of
the exact physical inverse-route TM2 output. -/
theorem FixedActualCSPRoutingResources.exists_inverseRouteWithPrintedLabels
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (permutation : Equiv.Perm (Fin (n + 1))) :
    let table : FinitePermutationTable := ⟨n, permutation⟩
    let cap := (actualPermutationTableCapProgram palette
      signatureEncoding).run
        (n + 1, R.inverseCrossing.val.itemCount)
    ∃ chosen : ChosenActualFixedWidthOperator palette (n + 1),
      (actualPermutationTableInverseWriter palette signatureEncoding
        R.inverseCrossing R.inverseCrossing.val.itemCount).run
          (table, n + 1) =
        (cap, chosen.actual.asAnyWidth) ∧
      (R.inverseRouteLabelWordsProgram).run table =
        chosen.labelWords := by
  dsimp only
  obtain ⟨chosen, hrun, hwords⟩ :=
    R.exists_chosenInverseRoute signatureEncoding n permutation
  exact ⟨chosen, hrun, by
    rw [R.inverseRouteLabelWordsProgram_run]
    exact hwords.symm⟩

/-- The direct route's source-paid label program likewise matches
the chosen certificate of its exact physical computed-cap output. -/
theorem FixedActualCSPRoutingResources.exists_directRouteWithPrintedLabels
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (permutation : Equiv.Perm (Fin (n + 1))) :
    let table : FinitePermutationTable := ⟨n, permutation⟩
    let cap := (actualPermutationTableCapProgram palette
      signatureEncoding).run
        (n + 1, R.crossing.val.itemCount)
    ∃ chosen : ChosenActualFixedWidthOperator palette (n + 1),
      (actualPermutationTableDirectProgram palette signatureEncoding).run
          (((table, n + 1), R.crossing.asAnyWidth),
            R.crossing.val.itemCount) =
        (cap, chosen.actual.asAnyWidth) ∧
      (R.directRouteLabelWordsProgram).run table =
        chosen.labelWords := by
  dsimp only
  let word := adjacentWordOfTable n permutation
  let cap := (actualPermutationTableCapProgram palette
    signatureEncoding).run (n + 1, R.crossing.val.itemCount)
  have hcap : actualPaletteWordPrefixCap palette signatureEncoding
      (n + 1) (4 * (n + 1))
      (4 * (n + 1) + R.crossing.val.itemCount)
      word.length ≤ cap := by
    change actualPaletteWordPrefixCap palette signatureEncoding
      (n + 1) (4 * (n + 1))
      (4 * (n + 1) + R.crossing.val.itemCount)
      word.length ≤
        (actualPermutationTableCapProgram palette
          signatureEncoding).run
            (n + 1, R.crossing.val.itemCount)
    rw [actualPermutationTableCapProgram_run]
    unfold actualPaletteWordPrefixCap
    gcongr
    exact adjacentWordOfTable_length_le n permutation
  obtain ⟨chosen, hrun, hwords⟩ :=
    R.exists_chosenAdjacentRoute_of_cap signatureEncoding n
      R.crossing.val.itemCount cap word le_rfl hcap
  refine ⟨chosen, ?_, ?_⟩
  · rw [actualPermutationTableDirectProgram_run,
      actualPermutationTableRouteProgram_run]
    simpa only [word, cap] using hrun
  · rw [R.directRouteLabelWordsProgram_run]
    exact hwords.symm

end SymPlGH.Bridge
