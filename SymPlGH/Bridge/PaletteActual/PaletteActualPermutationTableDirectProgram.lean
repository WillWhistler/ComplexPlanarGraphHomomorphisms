module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableRouteProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableCapProgram

/-!
# Public actual permutation routing with an internally computed cap

The standard TM2 takes a finite permutation table, redundant unary cable
width, one complete actual two-wire crossing code, and a unary budget for
that crossing's physical item count. It writes the quadratic adjacent word,
builds actual generator codes, computes a polynomial prefix cap, and folds
the generator codes into one actual fixed-palette gadget.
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

/-- The public source pays for the permutation table, unary width,
complete actual crossing code, and unary local item budget. The cap is
computed by a standard TM2 as part of this program. -/
noncomputable def actualPermutationTableDirectProgram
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
  let localBudget : Program _ _ Input N := projectSecond TNA N
  let tableWidth : Program _ _ Input TN :=
    (projectFirst TN A).comp source
  let width : Program _ _ Input N :=
    (projectSecond T N).comp tableWidth
  let computedCap :=
    (actualPermutationTableCapProgram palette signatureEncoding).comp
      (width.fanout localBudget)
  exact (actualPermutationTableRouteProgram palette
    signatureEncoding).comp (source.fanout computedCap)

/-- The direct compiler supplies the exact computed cap to the checked
table-to-route compiler. -/
theorem actualPermutationTableDirectProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n width localBudget : ℕ)
    (table : Fin (n + 1) → Fin (n + 1))
    (crossing : ActualPaletteAnyWidthOperator palette) :
    (actualPermutationTableDirectProgram palette
      signatureEncoding).run
        (((⟨n, table⟩, width), crossing), localBudget) =
      (actualPermutationTableRouteProgram palette
        signatureEncoding).run
          (((⟨n, table⟩, width), crossing),
            (actualPermutationTableCapProgram palette
              signatureEncoding).run (width, localBudget)) := by
  rfl

/-- From one actual weighted swap, a standard TM2 produces an actual
fixed-palette route for every supplied permutation table. The public
unary width and local item budget are sufficient to pay for all outputs;
no cap or adjacent word is supplied as an extra certificate. -/
theorem actualPermutationTableDirectProgram_matrix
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
      (actualPermutationTableDirectProgram palette
        signatureEncoding).run
          (((⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩,
              n + 1),
              actualTwoWireCrossingAsAnyWidth crossing hactual),
              localBudget) =
        (cap, result.asAnyWidth) ∧
      ∀ row column : Fin (n + 1) → Domain d,
        result.val.operatorMatrix row column =
          if row = column ∘ permutation then
            adjacentWordAmplitude weight
              ((adjacentWordOfTable n permutation).map
                (adjacentSlotOfFin n)) column
          else 0 := by
  dsimp only
  have hcomputed :
      (actualPermutationTableCapProgram palette
        signatureEncoding).run (n + 1, localBudget) =
      actualPaletteWordPrefixCap palette signatureEncoding
        (n + 1) (4 * (n + 1))
        (4 * (n + 1) + localBudget)
        ((n + 1) * (2 * n + 1)) := by
    rw [actualPermutationTableCapProgram_run]
    simp
  obtain ⟨result, hroute, hmatrixResult⟩ :=
    actualPermutationTableRouteProgram_matrix
      palette signatureEncoding n localBudget permutation weight
      crossing hactual hmatrix hlocal
  refine ⟨result, ?_, hmatrixResult⟩
  rw [actualPermutationTableDirectProgram_run, hcomputed]
  exact hroute

end SymPlGH.Bridge
