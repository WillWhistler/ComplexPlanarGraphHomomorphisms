module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthAdjacentCanonicalCode

/-!
# Canonical actual generator list from one local crossing code

The list is the semantic target for an encoded word-to-code writer. Every
entry is the uniform placement program's complete physical output. Its
matrix and item-count budget are proved positionwise, so the
capped list host yields an actual gadget for the full adjacent word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- A supplied word's complete actual gadget codes, with one code per
adjacent position, all built from the same local crossing resource. -/
noncomputable def actualAdjacentCanonicalCodes
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (word : List (Fin n))
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2) :
    List (ActualPaletteFixedWidthOperator palette (n + 1)) :=
  word.map fun index =>
    actualAdjacentCanonicalCode palette signatureEncoding n index
      crossing hactual

/-- The canonical complete codes realize the original weighted word
positionwise. -/
theorem actualAdjacentCanonicalCodes_correct
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (word : List (Fin n))
    (weight : Domain d → Domain d → F)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hmatrix : crossing.rectangularOperatorMatrix =
      weightedSwapMatrix weight) :
    ActualAdjacentCodeWord palette n weight word
      (actualAdjacentCanonicalCodes palette signatureEncoding n word
        crossing hactual) := by
  induction word with
  | nil => exact List.Forall₂.nil
  | cons index rest ih =>
      exact List.Forall₂.cons
        (actualAdjacentCanonicalCode_matrix palette
          signatureEncoding n index weight crossing hactual hmatrix)
        ih

/-- A unary local crossing budget gives one uniform budget for every
code in the canonical list, independently of the word length. -/
theorem actualAdjacentCanonicalCodes_itemCount_le
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n localBudget : ℕ) (word : List (Fin n))
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hlocal : crossing.itemCount ≤ localBudget) :
    ∀ code ∈ actualAdjacentCanonicalCodes palette
        signatureEncoding n word crossing hactual,
      code.val.itemCount ≤ 4 * (n + 1) + localBudget := by
  intro code hcode
  obtain ⟨index, _hindex, hcodeEq⟩ := List.mem_map.mp hcode
  subst code
  exact actualAdjacentCanonicalCode_itemCount_le palette
    signatureEncoding n localBudget index crossing hactual hlocal

end SymPlGH.Bridge
