module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCornerIdealOr
public import SymPlGH.Evaluation.Odd.Structure.CornerPointIdeal
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The diagonal ideals of the comparison code at the corners from one central point (Lemma 15.17)

Lemma 15.17 (the diagonal ideals give a block of dimension one (the inclusion of their
units uses the diagonal of Z and is a central idempotent by the product computation); the diagonal components are
even commutative ideals, spanned by these even vectors).

The inclusion of the units of the diagonal ideals is one structural point of the comparison code on the lift word,
also when passages exchange block units, so the diagonal ideal is stated through that point and not through position
blocks:

* `RNatCell.JPointIdeal`: a central idempotent point of the range on the lift word whose ideal is braided
  commutative for the cabled self-crossing, the unit a map out of its square;
* `RNatCell.jCornerIdealOr_of_point`: it gives `JCornerIdealOr`;
* `RNatCell.jCornersComm_of_point`: with the standard norm, braided commutative corners.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal SymPlGH.IdempotentCompletion.symmetric

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.UReal Notation.PLiftY Notation.HutY_2 Notation.PFixY Notation.PLawY
  Notation.PSymmY

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
