module

public import SymPlGH.Bridge.Palette.PaletteOppositeParallelJoinStep
public import SymPlGH.Bridge.Palette.PaletteBoundaryJuxtaposition

/-!
# Planar parallel joins of opposite-shore boundaries

A negative and a positive boundary of equal arity are placed side by
side. Consecutive adjacent joins connect all but two ports of each
boundary, leaving an ordered negative pair and positive pair. This is
the parallel bundle used in copy-fan amplification.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- The opposite-parallel word is `a` negative ports followed by `b` positive ports. -/
theorem oppositeParallelWord_eq_append (a b : ℕ) :
    oppositeParallelWord a b =
      Fin.append (fun _ : Fin a => false)
        (fun _ : Fin b => true) := by
  funext i
  cases i using Fin.addCases with
  | left j =>
      simp [oppositeParallelWord, show ¬a ≤ j.val by omega]
  | right j =>
      simp [oppositeParallelWord]

end SymPlGH.Bridge
