module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthAdjacentCodeWriter

/-!
# Exact semantics of the source-paid adjacent-code writer

At a genuine `Fin n` index and cable width `n+1`, clipping is inactive.
The complete output code is exactly the canonical actual adjacent code
constructed from the supplied two-wire crossing. This identifies the
standard-TM2 writer output with the structural word theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

private theorem retype_asAnyWidth
    {palette : Palette F d}
    (operator : ActualPaletteAnyWidthOperator palette)
    {width : ℕ} (hwidth : operator.val.1 = width) :
    (ActualPaletteAnyWidthOperator.retype operator hwidth).asAnyWidth =
      operator := by
  rcases operator with ⟨⟨actualWidth, gadget⟩, hactual⟩
  change actualWidth = width at hwidth
  cases hwidth
  rfl

/-- For one valid index, the writer's complete actual output is the
canonical fixed-width crossing code. -/
theorem actualAdjacentCodeWriterEntryProgram_run_fin
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (index : Fin n)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2) :
    (actualAdjacentCodeWriterEntryProgram palette
      signatureEncoding).run
        ((n + 1, actualTwoWireCrossingAsAnyWidth crossing hactual),
          index.val) =
      (actualAdjacentCanonicalCode palette signatureEncoding n
        index crossing hactual).asAnyWidth := by
  rw [actualAdjacentCodeWriterEntryProgram_run]
  have hleft : min index.val (n + 1) = index.val := by
    have := index.isLt
    omega
  have hright : n + 1 - (index.val + 2) =
      n - (index.val + 1) := by
    have := index.isLt
    omega
  rw [hleft, hright]
  unfold actualAdjacentCanonicalCode
  exact (retype_asAnyWidth _ _).symm

/-- The uniform retained-row TM2 writes precisely the complete list
of canonical actual generator codes for a finite adjacent word. -/
theorem actualAdjacentCodeWriterProgram_run_fin_word
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (word : List (Fin n))
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2) :
    (actualAdjacentCodeWriterProgram palette
      signatureEncoding).run
        ((n + 1, actualTwoWireCrossingAsAnyWidth crossing hactual),
          word.map Fin.val) =
      (actualAdjacentCanonicalCodes palette signatureEncoding n
        word crossing hactual).map
          ActualPaletteFixedWidthOperator.asAnyWidth := by
  rw [actualAdjacentCodeWriterProgram_run]
  simp only [actualAdjacentCanonicalCodes, List.map_map]
  congr 1
  funext index
  exact actualAdjacentCodeWriterEntryProgram_run_fin
    palette signatureEncoding n index crossing hactual

end SymPlGH.Bridge
