module

public import SymPlGH.Bridge.PaletteActual.PaletteActualGenericFixedRouteLabel
public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableInverseWriter

/-!
# Chosen labels for the physical inverse permutation route

The inverse writer reverses the *same* adjacent word and pads one
fixed projective reciprocal crossing at each slot. Its chosen vertex
labels are therefore one fixed inverse-crossing block per literal
swap. Reversal preserves the block count and its repeated flat stream.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {F : Type} [Field F] {d : ℕ}

/-- One compile-time chosen standard certificate for the fixed
projective reciprocal crossing. -/
noncomputable def FixedActualCSPRoutingResources.chosenInverseCrossing
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L) :
    ChosenActualFixedWidthOperator palette 2 := by
  let cert := Classical.choose R.inverseCrossing.property.2
  exact {
    actual := R.inverseCrossing
    certificate := cert
    standard := Classical.choose_spec R.inverseCrossing.property.2 }

/-- The exact inverse-route TM2 output carries the fixed reciprocal
crossing's labels, once per swap in the original finite-table word.
No palette labels are supplied by the public permutation table. -/
theorem FixedActualCSPRoutingResources.exists_chosenInverseRoute
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (permutation : Equiv.Perm (Fin (n + 1))) :
    let cap := (actualPermutationTableCapProgram palette
      signatureEncoding).run
        (n + 1, R.inverseCrossing.val.itemCount)
    ∃ chosen : ChosenActualFixedWidthOperator palette (n + 1),
      (actualPermutationTableInverseWriter palette signatureEncoding
        R.inverseCrossing R.inverseCrossing.val.itemCount).run
          (⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩,
            n + 1) =
        (cap, chosen.actual.asAnyWidth) ∧
      chosen.labelWords =
        (List.replicate
          (adjacentWordOfTable n permutation).length
          R.chosenInverseCrossing.labelWords).flatten := by
  dsimp only
  let word := adjacentWordOfTable n permutation
  let cap := (actualPermutationTableCapProgram palette
    signatureEncoding).run
      (n + 1, R.inverseCrossing.val.itemCount)
  have hcap : actualPaletteWordPrefixCap palette signatureEncoding
      (n + 1) (4 * (n + 1))
      (4 * (n + 1) + R.inverseCrossing.val.itemCount)
      word.reverse.length ≤ cap := by
    change actualPaletteWordPrefixCap palette signatureEncoding
      (n + 1) (4 * (n + 1))
      (4 * (n + 1) + R.inverseCrossing.val.itemCount)
      word.reverse.length ≤
        (actualPermutationTableCapProgram palette
          signatureEncoding).run
            (n + 1, R.inverseCrossing.val.itemCount)
    rw [List.length_reverse]
    rw [actualPermutationTableCapProgram_run]
    unfold actualPaletteWordPrefixCap
    gcongr
    exact adjacentWordOfTable_length_le n permutation
  obtain ⟨chosen, hrun, hwords⟩ :=
    exists_chosenAdjacentRoute_of_local_cap
      R.chosenInverseCrossing signatureEncoding n
      R.inverseCrossing.val.itemCount cap word.reverse
      le_rfl hcap
  refine ⟨chosen, ?_, ?_⟩
  · rw [actualPermutationTableInverseWriter_run]
    have hfixed : R.chosenInverseCrossing.actual.asAnyWidth =
        R.inverseCrossing.asAnyWidth := rfl
    rw [hfixed] at hrun
    simpa only [word, cap, List.map_reverse] using hrun
  · simpa only [List.length_reverse] using hwords

end SymPlGH.Bridge
