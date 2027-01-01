module

public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalWord
public import SymPlGH.Bridge.PaletteActual.PaletteActualProjectiveWordRecovery

/-!
# Recovering a diagonal word through its supplied scalar row

The chronological projective scalar is exactly the product of the
letter scalar row. Thus the fixed-presentation source-paid division
machine removes it from a closed query answer when every letter
scalar is nonzero.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

private theorem diagonalWordScalar_eq_initial_mul_prod
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {width : ℕ}
    (initial : F)
    (letters : List (ActualDiagonalWordLetter palette width)) :
    diagonalWordScalar initial letters =
      initial * (letters.map (·.scalar)).prod := by
  induction letters generalizing initial with
  | nil => simp [diagonalWordScalar]
  | cons letter rest ih =>
      change diagonalWordScalar (letter.scalar * initial) rest = _
      rw [ih]
      simp only [List.map_cons, List.prod_cons]
      ring

/-- The scalar of a diagonal word starting from one is the product of its letter scalars. -/
theorem diagonalWordScalar_one_eq_prod
    {F : Type} [Field F] {d : ℕ}
    {palette : Palette F d} {width : ℕ}
    (letters : List (ActualDiagonalWordLetter palette width)) :
    diagonalWordScalar 1 letters =
      (letters.map (·.scalar)).prod := by
  simpa using diagonalWordScalar_eq_initial_mul_prod 1 letters

end SymPlGH.Bridge
