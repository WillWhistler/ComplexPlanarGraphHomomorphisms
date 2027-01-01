module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedInverseCrossingAlgebra
public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableDirectProgram
public import SymPlGH.Complexity.Structured.FramedList

/-!
# Source-paid inverse of the exact public adjacent route

The physical inverse of a weighted route must reverse its exact
adjacent-crossing word. Computing an inverse permutation and routing
it afresh would in general use different paths and weight products.
This standard TM2 computes the forward word from the public table,
reverses it, pads one fixed projective reciprocal crossing at each
slot, and folds those actual codes under the proved source cap.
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

variable {F : Type} [Field F] {d : ℕ}

/-- The compiler parameter is one complete actual two-wire inverse
crossing code and its fixed unary item-count budget. The public source
contains only a finite permutation table and matching unary width. -/
noncomputable def actualPermutationTableInverseWriter
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (inverseCrossing : ActualPaletteFixedWidthOperator palette 2)
    (localBudget : ℕ) :
    Program (FinitePermutationTable × ℕ)
      (ℕ × ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding finitePermutationTableBitEncoding
        unaryNatBitEncoding)
      (cappedThreadStateEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)) := by
  let T := finitePermutationTableBitEncoding
  let N := unaryNatBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let Input := prodBitEncoding T N
  let table : Program _ _ Input T := projectFirst T N
  let width : Program _ _ Input N := projectSecond T N
  let dependentWord := adjacentTableWordProgram.comp table
  let naturalWord := adjacentWordAsNaturalListProgram.comp
    dependentWord
  let indices : Program _ _ Input (listBitEncoding natBitEncoding) :=
    (projectSecond natBitEncoding
      (listBitEncoding natBitEncoding)).comp naturalWord
  let reverse := (reverseFramedList natBitEncoding).comp indices
  let crossing : Program _ _ Input A :=
    constant Input A inverseCrossing.asAnyWidth
  let budget : Program _ _ Input N := constant Input N localBudget
  let cap := (actualPermutationTableCapProgram palette
    signatureEncoding).comp (width.fanout budget)
  exact (actualAdjacentRouteProgram palette signatureEncoding).comp
    (((width.fanout crossing).fanout reverse).fanout cap)

/-- The inverse writer writes the boundary of the inverse permutation table. -/
@[simp] theorem actualPermutationTableInverseWriter_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (inverseCrossing : ActualPaletteFixedWidthOperator palette 2)
    (localBudget : ℕ)
    (n width : ℕ)
    (table : Fin (n + 1) → Fin (n + 1)) :
    (actualPermutationTableInverseWriter palette signatureEncoding
      inverseCrossing localBudget).run (⟨n, table⟩, width) =
      (actualAdjacentRouteProgram palette signatureEncoding).run
        (((width, inverseCrossing.asAnyWidth),
          ((adjacentWordOfTable n table).map Fin.val).reverse),
          (actualPermutationTableCapProgram palette
            signatureEncoding).run (width, localBudget)) := by
  rfl

/-- The output cancels the **same** public table route used by the
forward compiler, with scalar equal to the fixed local scalar raised
to the actual route length. -/
theorem actualPermutationTableInverseWriter_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n localBudget : ℕ)
    (permutation : Equiv.Perm (Fin (n + 1)))
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (scalar : Fˣ)
    (inverseCrossing : ActualPaletteFixedWidthOperator palette 2)
    (hmatrix : inverseCrossing.val.operatorMatrix =
      weightedSwapMatrix
        (fun x y => (scalar : F) * (weight y x)⁻¹))
    (hlocal : inverseCrossing.val.itemCount ≤ localBudget) :
    let cap := actualPaletteWordPrefixCap palette signatureEncoding
      (n + 1) (4 * (n + 1))
      (4 * (n + 1) + localBudget) ((n + 1) * (2 * n + 1))
    ∃ result : ActualPaletteFixedWidthOperator palette (n + 1),
      (actualPermutationTableInverseWriter palette signatureEncoding
        inverseCrossing localBudget).run
          (⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩,
            n + 1) = (cap, result.asAnyWidth) ∧
      result.val.operatorMatrix *
          adjacentWordMatrix weight
            ((adjacentWordOfTable n permutation).map
              (adjacentSlotOfFin n)) =
        ((scalar ^ (adjacentWordOfTable n permutation).length : Fˣ)
          : F) • 1 := by
  dsimp only
  let word := adjacentWordOfTable n permutation
  have hcap : actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget) word.reverse.length ≤
      actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget)
        ((n + 1) * (2 * n + 1)) := by
    rw [List.length_reverse]
    unfold actualPaletteWordPrefixCap
    gcongr
    exact adjacentWordOfTable_length_le n permutation
  obtain ⟨result, hrun, hvalue⟩ :=
    actualAdjacentRouteProgram_matrix_of_cap palette
      signatureEncoding n localBudget
      (actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget)
        ((n + 1) * (2 * n + 1)))
      word.reverse
      (fun x y => (scalar : F) * (weight y x)⁻¹)
      inverseCrossing.val inverseCrossing.property
      (by simpa only [rectangularOperatorMatrix_square] using hmatrix)
      hlocal hcap
  refine ⟨result, ?_, ?_⟩
  · rw [actualPermutationTableInverseWriter_run,
      actualPermutationTableCapProgram_run]
    simpa [word, actualTwoWireCrossingAsAnyWidth,
      ActualPaletteFixedWidthOperator.asAnyWidth] using hrun
  · rw [hvalue]
    have hactual : weightedSwapMatrix
        (fun x y => (scalar : F) * (weight y x)⁻¹) ∈
        actualRectangularValues palette 2 2 := by
      apply (mem_actualRectangularValues_iff palette 2 2 _).mpr
      exact ⟨inverseCrossing.val, inverseCrossing.property,
        by simpa only [rectangularOperatorMatrix_square] using hmatrix⟩
    simpa only [List.map_reverse, List.length_map] using
      adjacentWordMatrix_reverse_projectiveReciprocal_mul
        palette weight hweight scalar hactual
        (word.map (adjacentSlotOfFin n))

end SymPlGH.Bridge
