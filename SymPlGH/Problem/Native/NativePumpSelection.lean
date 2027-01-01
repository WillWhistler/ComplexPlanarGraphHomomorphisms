module

public import SymPlGH.Problem.Native.NativeNeutralUniformWidths
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Select an actual full-row pump by ratio and rank

The palette is fixed and both shores have the same size. Each
candidate contains a literal placed neutral return. The two class
sizes and rank are bounded by the number of colours, so their
lexicographically ordered rational ratio and rank attain a maximum.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The common numbering on either shore of a square presentation. -/
def NativeNeutralReturn.squareColour (side : Bool) (i : Fin q) :
    NativeNeutralReturn.Colours q q side := by
  cases side <;> exact i

/-- A full-row spectral pump with an actual return in the fixed
residue palette, with its literal shore retained for competitors. -/
structure NativeFullRowPump (P : Presentation q q) (R : ResiduePalette P) where
  side : Bool
  gadget : NativeNeutralReturn P R side
  real_table : Matrix (Fin q) (Fin q) ℝ
  read : ∀ i j, P.field.complexEmbedding
    (gadget.table (NativeNeutralReturn.squareColour side i) (NativeNeutralReturn.squareColour side j)) =
      (real_table i j : ℂ)
  positive : real_table.PosSemidef
  nonnegative : ∀ i j, 0 ≤ real_table i j
  positiveDiagonal : ∀ i, 0 < real_table i i
  spectral : ∃ i j, 0 < positive.isHermitian.eigenvalues i ∧ 0 < positive.isHermitian.eigenvalues j ∧
    positive.isHermitian.eigenvalues i ≠ positive.isHermitian.eigenvalues j

namespace NativeFullRowPump

/-- The number of colours linked by a nonzero entry to the anchor. -/
def supportWidth (X : NativeFullRowPump P R) (anchor : Fin q) : ℕ :=
  Nat.card {j // X.real_table anchor j ≠ 0}

/-- The number of colours whose entire row equals the anchor row. -/
def twinWidth (X : NativeFullRowPump P R) (anchor : Fin q) : ℕ :=
  Nat.card {j // X.real_table anchor = X.real_table j}

/-- Use the exact rational ratio before any divisibility
conclusion about the two class sizes. -/
def ratio (X : NativeFullRowPump P R) (anchor : Fin q) : ℚ :=
  (X.supportWidth anchor : ℚ) / X.twinWidth anchor

/-- The actual positive unary laws on the two shores make the
numerator and denominator independent of the chosen anchor. -/
theorem widths_eq (X : NativeFullRowPump P R)
    (uniform : ∀ side, NativeNeutralUnary.PositiveValuesConstant P R side) (a b : Fin q) :
    X.supportWidth a = X.supportWidth b ∧ X.twinWidth a = X.twinWidth b := by
  rcases X with ⟨side,g,A,read,psd,nonnegative,positiveDiag,spectral⟩
  cases side
  · have widths := g.uniformWidths_of_positiveUnaries (uniform false) A read psd nonnegative positiveDiag b
    exact ⟨widths.2.1 a, widths.2.2 a⟩
  · have widths := g.uniformWidths_of_positiveUnaries (uniform true) A read psd nonnegative positiveDiag b
    exact ⟨widths.2.1 a, widths.2.2 a⟩

/-- If the positive values of the neutral unaries are constant on both sides, a native full-row
    pump has the same ratio at every colour. -/
theorem ratio_eq (X : NativeFullRowPump P R)
    (uniform : ∀ side, NativeNeutralUnary.PositiveValuesConstant P R side) (a b : Fin q) :
    X.ratio a = X.ratio b := by
  obtain ⟨support,twin⟩ := X.widths_eq uniform a b
  rw [ratio, ratio, support, twin]

private theorem size_le (p : Fin q → Prop) : Nat.card {i // p i} ≤ q := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using Fintype.card_subtype_le p

end NativeFullRowPump
end SymPlGH.TwoSorted
