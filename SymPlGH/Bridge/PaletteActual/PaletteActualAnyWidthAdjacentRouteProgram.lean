module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthAdjacentCodeWriterCorrect

/-!
# A public source-paid variable-width adjacent-route program

The input contains a unary cable width, one complete actual local
crossing code, a framed binary-index word, and a unary prefix cap.
The standard TM2 writes all complete generator codes and then feeds them
to the capped actual-word fold. At valid `Fin n` indices and a sufficient
input-paid cap, the result is an actual fixed-palette gadget with the
exact weighted adjacent-word matrix.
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

/-- One standard TM2 composes the source-paid writer with the source-paid
capped fold. All complete crossing, intermediate and final palette-label
codes occur in the checked machine interface. -/
noncomputable def actualAdjacentRouteProgram
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program
      (((ℕ × ActualPaletteAnyWidthOperator palette) × List ℕ) × ℕ)
      (ℕ × ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding
        (prodBitEncoding
          (prodBitEncoding unaryNatBitEncoding
            (actualPaletteAnyWidthOperatorBitEncoding palette
              signatureEncoding))
          (listBitEncoding natBitEncoding))
        unaryNatBitEncoding)
      (cappedThreadStateEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding)) := by
  let N := unaryNatBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let R := prodBitEncoding N A
  let W := prodBitEncoding R (listBitEncoding natBitEncoding)
  let Input := prodBitEncoding W N
  let source : Program _ _ Input W := projectFirst W N
  let cap : Program _ _ Input N := projectSecond W N
  let retained : Program _ _ Input R :=
    (projectFirst R (listBitEncoding natBitEncoding)).comp source
  let width : Program _ _ Input N :=
    (projectFirst N A).comp retained
  let initial : Program _ _ Input A :=
    (actualPaletteAnyWidthIdentityProgramRawBacked palette
      signatureEncoding).comp width
  let state := cap.fanout initial
  let codes := (actualAdjacentCodeWriterProgram palette
    signatureEncoding).comp source
  exact (actualPaletteAnyWidthWordCappedFoldProgram palette
    signatureEncoding).comp (state.fanout codes)

/-- The adjacent route program prints the actual adjacent route of the given width. -/
@[simp] theorem actualAdjacentRouteProgram_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width cap : ℕ)
    (crossing : ActualPaletteAnyWidthOperator palette)
    (indices : List ℕ) :
    (actualAdjacentRouteProgram palette signatureEncoding).run
        (((width, crossing), indices), cap) =
      (actualPaletteAnyWidthWordCappedFoldProgram palette
        signatureEncoding).run
          ((cap, (actualPaletteAnyWidthIdentityProgramRawBacked
            palette signatureEncoding).run width),
            (actualAdjacentCodeWriterProgram palette
              signatureEncoding).run ((width, crossing), indices)) := rfl

/-- If the source word consists of valid adjacent indices and the
supplied unary cap covers the explicit fixed-palette polynomial bound,
the public TM2 prints an actual width-`n+1` gadget with exactly the
weighted adjacent-word matrix. -/
theorem actualAdjacentRouteProgram_matrix_of_cap
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n localBudget cap : ℕ)
    (word : List (Fin n))
    (weight : Domain d → Domain d → F)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hmatrix : crossing.rectangularOperatorMatrix =
      weightedSwapMatrix weight)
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
      result.val.operatorMatrix =
        adjacentWordMatrix weight
          (word.map (adjacentSlotOfFin n)) := by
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
    have hcovered := actualPaletteWordPrefixCap_covers
      palette signatureEncoding (n + 1) (4 * (n + 1))
      (4 * (n + 1) + localBudget) initial codes
      hinitial hbudget consumed remaining hsplit
    exact hcovered.trans (by simpa [codes,
      actualAdjacentCanonicalCodes] using hcap)
  obtain ⟨result, hprogram, hvalue⟩ :=
    actualPaletteAnyWidthWordCappedFoldProgram_matrix_of_prefixBound
      palette signatureEncoding (n + 1) cap initial codes hprefix
  refine ⟨result, ?_, ?_⟩
  · rw [actualAdjacentRouteProgram_run,
      actualAdjacentCodeWriterProgram_run_fin_word]
    exact hprogram
  · rw [hvalue]
    change codes.foldl (fun matrix code =>
        code.val.operatorMatrix * matrix)
      (OrderedGadget.identity F d (n + 1)).operatorMatrix = _
    rw [OrderedGadget.operatorMatrix_identity,
      actualAdjacentCodeWord_foldl_matrix palette n weight
        word codes
        (actualAdjacentCanonicalCodes_correct palette
          signatureEncoding n word weight crossing hactual hmatrix)]
    simp

end SymPlGH.Bridge
