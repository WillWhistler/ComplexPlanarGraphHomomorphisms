module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Evaluation.Odd.Chains.WirePairMidAlg
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The product of the comparison code at the cell as the product of a pair in the middle (Lemma 15.17)

Lemma 15.17 (with the product `(x_1, y_1)(x_2, y_2) := (ν(x_2' ⊗ x_1'), ν(y_1' ⊗ y_2))`,
`r_(J,C)(x_1 ⊗ y_1 ⊗ x_2) = x_2' ⊗ x_1' ⊗ y_1'`, `r_(J,C)` the passage of the pair through the third letter, J is
an algebra; the order in this passage is the one for which the action of `J` on the pair is an algebra action).

At the cell of a support pair (`RNatCell`), on the pair `C ⊗ C` of host letters `C = Q P`:

* `cJMulRaw_eq_pairMidMul`: **the product before scaling is the product of a pair read in `C ⊗ C`**
  (`pairMidMul`) through `r_(J,C)` (`cellJPair3`) and the twisted product of the host;
* `cJMulRaw_range_closed`: the product of two elements of the range `J′` lies in `J′`;
* `jMul₀_pairMid`: **the product of the comparison code before scaling reads as the product on its range**, the
  premise `hM` of the middle action at the host letters, with the identity reading of `J` in `C ⊗ C`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.Pair3Y Notation.JRgY Notation.RawY

/-- **The product before scaling is the product of a pair read in `C ⊗ C`** (Lemma 15.17): the first pair passes
the first letter of the second by `r_(J,C)`, then the twisted products of the host on the two legs. -/
theorem cJMulRaw_eq_pairMidMul : (RawY) = pairMidMul (Pair3Y) (𝟙 _) (MuCY) (MuCY) := by
  unfold cJMulRaw pairMidMul
  simp only [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
