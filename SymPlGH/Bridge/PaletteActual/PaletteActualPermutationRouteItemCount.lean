module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableInverseWriter

/-!
# Structural size of fixed-crossing permutation routes

The output code of a source-paid route cannot be bounded in item count
merely from its bit length, since free circles have binary counts.
This module counts the actual gluing operations instead.  It is the
first ingredient of a public cap for a whole CSP factor word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

/-- The complete actual route code has item count linear in the
number of routed adjacent crossings and the unary cable width. -/
theorem actualAdjacentRouteProgram_itemCount_of_cap
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n localBudget cap : ℕ)
    (word : List (Fin n))
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hlocal : crossing.itemCount ≤ localBudget)
    (hcap : actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget) word.length ≤ cap) :
    ∃ result : ActualPaletteFixedWidthOperator palette (n + 1),
      (actualAdjacentRouteProgram palette signatureEncoding).run
          (((n + 1,
              actualTwoWireCrossingAsAnyWidth crossing hactual),
              word.map Fin.val), cap) =
        (cap, result.asAnyWidth) ∧
      result.val.itemCount ≤
        4 * (n + 1) +
          word.length * (4 * (n + 1) + localBudget) := by
  let codes := actualAdjacentCanonicalCodes palette signatureEncoding
    n word crossing hactual
  let initial : ActualPaletteFixedWidthOperator palette (n + 1) :=
    ⟨OrderedGadget.identity F d (n + 1),
      (paletteRectangularGadgetClass palette).identity_mem (n + 1)⟩
  have hbudget : ∀ code ∈ codes,
      code.val.itemCount ≤ 4 * (n + 1) + localBudget :=
    actualAdjacentCanonicalCodes_itemCount_le palette
      signatureEncoding n localBudget word crossing hactual hlocal
  have hinitial : initial.val.itemCount ≤ 4 * (n + 1) := by
    exact (OrderedGadget.identity_itemCount F d (n + 1)).le
  have hprefix : ∀ consumed remaining,
      codes.map ActualPaletteFixedWidthOperator.asAnyWidth =
          consumed ++ remaining →
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding).size
        (stateAfter
          (actualPaletteAnyWidthWordStepProgram palette
            signatureEncoding).run initial.asAnyWidth consumed) ≤ cap := by
    intro consumed remaining hsplit
    exact (actualPaletteWordPrefixCap_covers
      palette signatureEncoding (n + 1) (4 * (n + 1))
      (4 * (n + 1) + localBudget) initial codes
      hinitial hbudget consumed remaining hsplit).trans
        (by simpa [codes, actualAdjacentCanonicalCodes] using hcap)
  obtain ⟨result, hresult, hcount⟩ :=
    actualPaletteAnyWidthWordStep_stateAfter_itemCount_le
      palette signatureEncoding (n + 1)
      (4 * (n + 1) + localBudget) initial codes hbudget
  have hidentity :
      (actualPaletteAnyWidthIdentityProgramRawBacked palette
        signatureEncoding).run (n + 1) = initial.asAnyWidth := by
    apply Subtype.ext
    exact actualPaletteAnyWidthIdentityProgramRawBacked_run_val
      palette signatureEncoding (n + 1)
  refine ⟨result, ?_, ?_⟩
  · rw [actualAdjacentRouteProgram_run,
      actualAdjacentCodeWriterProgram_run_fin_word, hidentity]
    rw [actualPaletteAnyWidthWordCappedFoldProgram_run_of_prefixBound
      palette signatureEncoding cap initial.asAnyWidth
      (codes.map ActualPaletteFixedWidthOperator.asAnyWidth) hprefix]
    change (cap, stateAfter
      (actualPaletteAnyWidthWordStepProgram palette
        signatureEncoding).run initial.asAnyWidth
        (codes.map ActualPaletteFixedWidthOperator.asAnyWidth)) = _
    rw [hresult]
  · have hlength : codes.length = word.length := by
      simp [codes, actualAdjacentCanonicalCodes]
    rw [hlength] at hcount
    omega

/-- The direct public permutation-table compiler has a uniform
quadratic-word structural budget, independent of signature values. -/
theorem actualPermutationTableDirectProgram_itemCount
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n localBudget : ℕ)
    (permutation : Equiv.Perm (Fin (n + 1)))
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hlocal : crossing.itemCount ≤ localBudget) :
    let cap := actualPaletteWordPrefixCap palette signatureEncoding
      (n + 1) (4 * (n + 1))
      (4 * (n + 1) + localBudget) ((n + 1) * (2 * n + 1))
    ∃ result : ActualPaletteFixedWidthOperator palette (n + 1),
      (actualPermutationTableDirectProgram palette
        signatureEncoding).run
          (((⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩,
              n + 1),
            actualTwoWireCrossingAsAnyWidth crossing hactual),
            localBudget) = (cap, result.asAnyWidth) ∧
      result.val.itemCount ≤
        4 * (n + 1) +
          ((n + 1) * (2 * n + 1)) *
            (4 * (n + 1) + localBudget) := by
  dsimp only
  let word := adjacentWordOfTable n permutation
  have hcap : actualPaletteWordPrefixCap palette signatureEncoding
      (n + 1) (4 * (n + 1))
      (4 * (n + 1) + localBudget) word.length ≤
      actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget)
        ((n + 1) * (2 * n + 1)) := by
    unfold actualPaletteWordPrefixCap
    gcongr
    exact adjacentWordOfTable_length_le n permutation
  obtain ⟨result, hrun, hcount⟩ :=
    actualAdjacentRouteProgram_itemCount_of_cap palette
      signatureEncoding n localBudget
      (actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget)
        ((n + 1) * (2 * n + 1)))
      word crossing hactual hlocal hcap
  refine ⟨result, ?_, ?_⟩
  · rw [actualPermutationTableDirectProgram_run,
      actualPermutationTableRouteProgram_run,
      actualPermutationTableCapProgram_run]
    exact hrun
  · exact hcount.trans (by
      dsimp only [word]
      have hlen := adjacentWordOfTable_length_le n permutation
      have hmul := Nat.mul_le_mul_right
        (4 * (n + 1) + localBudget) hlen
      omega)

/-- The reciprocal route uses the same number of physical crossings
as the forward route, so it has the same structural bound with the
fixed inverse-crossing item budget. -/
theorem actualPermutationTableInverseWriter_itemCount
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n localBudget : ℕ)
    (permutation : Equiv.Perm (Fin (n + 1)))
    (inverseCrossing : OrderedGadget F d (2 + 2))
    (hactual : inverseCrossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hlocal : inverseCrossing.itemCount ≤ localBudget) :
    let cap := actualPaletteWordPrefixCap palette signatureEncoding
      (n + 1) (4 * (n + 1))
      (4 * (n + 1) + localBudget) ((n + 1) * (2 * n + 1))
    ∃ result : ActualPaletteFixedWidthOperator palette (n + 1),
      (actualPermutationTableInverseWriter palette
        signatureEncoding ⟨inverseCrossing, hactual⟩
        localBudget).run
          (⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩,
            n + 1) = (cap, result.asAnyWidth) ∧
      result.val.itemCount ≤
        4 * (n + 1) +
          ((n + 1) * (2 * n + 1)) *
            (4 * (n + 1) + localBudget) := by
  dsimp only
  let word := (adjacentWordOfTable n permutation).reverse
  have hcap : actualPaletteWordPrefixCap palette signatureEncoding
      (n + 1) (4 * (n + 1))
      (4 * (n + 1) + localBudget) word.length ≤
      actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget)
        ((n + 1) * (2 * n + 1)) := by
    rw [show word.length =
      (adjacentWordOfTable n permutation).length from by
        simp [word]]
    unfold actualPaletteWordPrefixCap
    gcongr
    exact adjacentWordOfTable_length_le n permutation
  obtain ⟨result, hrun, hcount⟩ :=
    actualAdjacentRouteProgram_itemCount_of_cap palette
      signatureEncoding n localBudget
      (actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget)
        ((n + 1) * (2 * n + 1)))
      word inverseCrossing hactual hlocal hcap
  refine ⟨result, ?_, ?_⟩
  · rw [actualPermutationTableInverseWriter_run,
      actualPermutationTableCapProgram_run]
    simpa [word, actualTwoWireCrossingAsAnyWidth,
      ActualPaletteFixedWidthOperator.asAnyWidth] using hrun
  · exact hcount.trans (by
      have hlen := adjacentWordOfTable_length_le n permutation
      have hmul := Nat.mul_le_mul_right
        (4 * (n + 1) + localBudget) hlen
      simp only [word, List.length_reverse] at *
      omega)

end SymPlGH.Bridge
