module

public import SymPlGH.Bridge.Challenge.ChallengeClosedLabelled

/-! Reading a palette entry in reversed physical port order. -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} {K : Type} [Zero K]

/-- Reading a left palette entry in reversed port order gives the left signature at the reversed
    assignment. -/
theorem closedPaletteSignature_valid_left
    (palette : Palette K d)
    (label : Fin palette.left.length)
    (assignment : Fin (palette.left.get label).arity → Fin d) :
    closedPaletteSignature palette (palette.left.get label).arity
      (false, label.val) assignment =
        (palette.left.get label).table (assignment ∘ Fin.rev) := by
  simp [closedPaletteSignature, label.isLt, Function.comp_def]

/-- Reading a right palette entry in reversed port order gives the right signature at the reversed
    assignment. -/
theorem closedPaletteSignature_valid_right
    (palette : Palette K d)
    (label : Fin palette.right.length)
    (assignment : Fin (palette.right.get label).arity → Fin d) :
    closedPaletteSignature palette (palette.right.get label).arity
      (true, label.val) assignment =
        (palette.right.get label).table (assignment ∘ Fin.rev) := by
  simp [closedPaletteSignature, label.isLt, Function.comp_def]

end SymPlGH.Bridge
