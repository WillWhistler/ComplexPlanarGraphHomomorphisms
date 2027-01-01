module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The codes of a cell given at their left letters, one for each sort

See Section 15.

A code of the cell on a word of the cell with the passages of the word through `W` and `Wᵛ` and the data of its
opened word (`RNatCell.CellSortCode`) is a new code given at its left letters (`CellSortCode.leftCode`) at a period
above `2`; the periods `2 ^ s`, `1 < s`, of the record are above `2` (`two_lt_two_pow_of_one_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces

/-- The periods `2 ^ s`, `1 < s`, are above `2`. -/
theorem two_lt_two_pow_of_one_lt {s : ℕ} (hs : 1 < s) : 2 < 2 ^ s :=
  lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hs)

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.TwoSorted.MarkedRectangularOperator

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped Notation.LObjY Notation.AlphY

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **A code of the cell with the passages of its word through the letters** (for Lemma 15.17): a code
on a word of the cell, the passages of the word through `W` and `Wᵛ`, and the data of the code at its opened word. -/
structure CellSortCode (Y : RNatCell S C finite) where
  /-- The word of the code. -/
  U : Detectors.Alpha.AWords (LObjY)
  /-- The projection of the code. -/
  e : U ⟶ U
  /-- The product of the code. -/
  mu : U ⊗ U ⟶ U
  /-- The unit of the code. -/
  u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U
  /-- The code on the word. -/
  K : CellWordCode Y U e mu u
  /-- The projection of the passages. -/
  Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U
  /-- The passages of the word through `W` and `Wᵛ`. -/
  Pw : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom
  /-- The data of the code at its opened word. -/
  Hd : CellLetterData Y K Pw

/-- **A code of the cell given at its left letters** (Lemma 15.17), at a period above `2`. -/
def CellSortCode.leftCode {Y : RNatCell S C finite} (c : CellSortCode Y) (hper : 2 < period) : LeftOpenedCode S :=
  cellLeftOpenedCode Y c.K c.Pw hper c.Hd

end RNatCell

end SymPlGH.Evaluation.Odd.Record
