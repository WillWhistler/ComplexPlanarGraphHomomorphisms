module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthAdjacentRouteProgram
public import SymPlGH.Bridge.PermutationTableWordNaturalProgram

/-!
# Public variable-width actual route from a finite permutation table

The source contains a complete finite table, a redundant unary cable
width, one complete actual local crossing code, and a unary prefix cap.
The width equality and cap bound are explicit correctness hypotheses.
The standard TM2 first writes the adjacent-index word, then writes its
complete actual generator-code list, then folds those codes into one
actual gadget. All intermediate encodings and their polynomial costs
come from the checked component programs.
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

/-- The public source pays for the finite table, a unary width, the
complete actual crossing code, and the unary fold cap. -/
noncomputable def actualPermutationTableRouteProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (((FinitePermutationTable × ℕ) ×
          ActualPaletteAnyWidthOperator palette) × ℕ)
      (ℕ × ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (prodBitEncoding
          (prodBitEncoding finitePermutationTableBitEncoding
            unaryNatBitEncoding)
          (actualPaletteAnyWidthOperatorBitEncoding palette
            signatureEncoding))
        unaryNatBitEncoding)
      (cappedThreadStateEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)) := by
  let T := finitePermutationTableBitEncoding
  let N := unaryNatBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let TN := prodBitEncoding T N
  let TNA := prodBitEncoding TN A
  let Input := prodBitEncoding TNA N
  let source : Program _ _ Input TNA := projectFirst TNA N
  let cap : Program _ _ Input N := projectSecond TNA N
  let tableWidth : Program _ _ Input TN :=
    (projectFirst TN A).comp source
  let table : Program _ _ Input T :=
    (projectFirst T N).comp tableWidth
  let width : Program _ _ Input N :=
    (projectSecond T N).comp tableWidth
  let crossing : Program _ _ Input A :=
    (projectSecond TN A).comp source
  let word := adjacentTableWordProgram.comp table
  let naturalWord := adjacentWordAsNaturalListProgram.comp word
  let indices : Program _ _ Input (listBitEncoding natBitEncoding) :=
    (projectSecond natBitEncoding
      (listBitEncoding natBitEncoding)).comp naturalWord
  let routeInput := ((width.fanout crossing).fanout indices).fanout cap
  exact (actualAdjacentRouteProgram palette
    signatureEncoding).comp routeInput

/-- The public machine uses exactly the proved finite-table word and
the supplied unary width, crossing code, and cap. -/
theorem actualPermutationTableRouteProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n width cap : ℕ)
    (table : Fin (n + 1) → Fin (n + 1))
    (crossing : ActualPaletteAnyWidthOperator palette) :
    (actualPermutationTableRouteProgram palette
      signatureEncoding).run
        (((⟨n, table⟩, width), crossing), cap) =
      (actualAdjacentRouteProgram palette signatureEncoding).run
        (((width, crossing),
            (adjacentWordOfTable n table).map Fin.val), cap) := by
  rfl

/-- On a permutation table and an adequate source-paid unary cap, one
standard TM2 constructs an actual fixed-palette route with the exact
weighted matrix of the table's adjacent-transposition word. -/
theorem actualPermutationTableRouteProgram_matrix_of_cap
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n localBudget cap : ℕ)
    (permutation : Equiv.Perm (Fin (n + 1)))
    (weight : Domain d → Domain d → F)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hmatrix : crossing.rectangularOperatorMatrix =
      weightedSwapMatrix weight)
    (hlocal : crossing.itemCount ≤ localBudget)
    (hcap : actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget)
        (adjacentWordOfTable n permutation).length ≤ cap) :
    ∃ result : ActualPaletteFixedWidthOperator palette (n + 1),
      (actualPermutationTableRouteProgram palette
        signatureEncoding).run
          (((⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩,
              n + 1),
              actualTwoWireCrossingAsAnyWidth crossing hactual),
              cap) =
        (cap, result.asAnyWidth) ∧
      result.val.operatorMatrix =
        adjacentWordMatrix weight
          ((adjacentWordOfTable n permutation).map
            (adjacentSlotOfFin n)) := by
  obtain ⟨result, hprogram, hmatrixResult⟩ :=
    actualAdjacentRouteProgram_matrix_of_cap
      palette signatureEncoding n localBudget cap
      (adjacentWordOfTable n permutation) weight crossing
      hactual hmatrix hlocal hcap
  refine ⟨result, ?_, hmatrixResult⟩
  rw [actualPermutationTableRouteProgram_run]
  exact hprogram

/-- The standard source cap may be chosen from the proved quadratic
length bound, before the table word is computed. Its unary value is an
explicit public resource of the compiler. -/
theorem actualPermutationTableRouteProgram_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n localBudget : ℕ)
    (permutation : Equiv.Perm (Fin (n + 1)))
    (weight : Domain d → Domain d → F)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hmatrix : crossing.rectangularOperatorMatrix =
      weightedSwapMatrix weight)
    (hlocal : crossing.itemCount ≤ localBudget) :
    let cap := actualPaletteWordPrefixCap palette signatureEncoding
      (n + 1) (4 * (n + 1))
      (4 * (n + 1) + localBudget) ((n + 1) * (2 * n + 1))
    ∃ result : ActualPaletteFixedWidthOperator palette (n + 1),
      (actualPermutationTableRouteProgram palette
        signatureEncoding).run
          (((⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩,
              n + 1),
              actualTwoWireCrossingAsAnyWidth crossing hactual),
              cap) =
        (cap, result.asAnyWidth) ∧
      ∀ row column : Fin (n + 1) → Domain d,
        result.val.operatorMatrix row column =
          if row = column ∘ permutation then
            adjacentWordAmplitude weight
              ((adjacentWordOfTable n permutation).map
                (adjacentSlotOfFin n)) column
          else 0 := by
  dsimp only
  have hcap : actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget)
        (adjacentWordOfTable n permutation).length ≤
      actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget)
        ((n + 1) * (2 * n + 1)) := by
    unfold actualPaletteWordPrefixCap
    gcongr
    exact adjacentWordOfTable_length_le n permutation
  obtain ⟨result, hprogram, hmatrixResult⟩ :=
    actualPermutationTableRouteProgram_matrix_of_cap
      palette signatureEncoding n localBudget
      (actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget)
        ((n + 1) * (2 * n + 1)))
      permutation weight crossing hactual hmatrix hlocal hcap
  refine ⟨result, hprogram, ?_⟩
  intro row column
  rw [hmatrixResult, adjacentWordMatrix_apply,
    adjacentWordAssignment_fin_slots,
    (adjacentWordOfTable_correct n permutation).1]

end SymPlGH.Bridge
