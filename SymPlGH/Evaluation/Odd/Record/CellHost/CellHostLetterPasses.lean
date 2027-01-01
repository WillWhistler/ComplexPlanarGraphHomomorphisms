module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableLifts
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the host of the cell through the letters with the identity projection (Lemma 15.17)

Lemma 15.17 (the passages of the word of a code of the cell through `W` and `Wᵛ`), Lemma 15.16,
Section 15 (the passage of the host is the cable of the strands; the structural maps are natural for the passages
through `W` and `Wᵛ`), Section 15.

The passages of the uncut host of the cell through `W` and `Wᵛ` are passages of the host word with the identity as
projection, the identity as the second projection, and the unscaled product and unit of the code of the centre
(`RNatCell.hostLetterPasses`): they are actual, pass the product and flip the unit (Section 15), and the passage
through `Wᵛ` is the genuine mate of the passage through `W`. The passage through a letter cut by the identity
projection is the passage of the host through the letter (`RNatCell.letterHostPass_hostLetterPasses`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY
/-- The identity cut of a passage is natural for the identity. -/
theorem _root_.SymPlGH.Evaluation.Odd.Detectors.id_cut_natural {K : Type*} [Category K] [MonoidalCategory K]
    {X L : K} (p : X ⊗ L ⟶ L ⊗ X) : (𝟙 X ▷ L) ≫ p = p ≫ (L ◁ 𝟙 X) := by
  rw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

open scoped Notation.HostY Notation.BraidedY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
