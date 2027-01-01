module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The code of the cell given by a range Frobenius algebra on a word (Lemma 15.17)

Lemma 15.17 (special dagger Frobenius by flattening: a code of the cell is given on a word by
a projection, a product and a unit with the laws of a special dagger Frobenius algebra on the range of the
projection; the scales of the product and the unit in the field).

A Frobenius algebra on the range of a projection of a word of the cell, with its product and unit before scaling
actual and the scales in the field, gives a code of the cell on the word (`CellWordCode.ofRangeFrobenius`): the laws
of the code are those of the range before scaling.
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

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.AWY

namespace CellWordCode

/-- **A code given on a word by a range Frobenius algebra** (Lemma 15.17): the projection of the range with its product
and unit before scaling, actual, and the scales in the field. -/
noncomputable def ofRangeFrobenius {Z : Detectors.Alpha.AWords (LObjY)} (B : RangeFrobenius (AWY) Z)
    {mu : Z ⊗ Z ⟶ Z} {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Z} {a b : ℂ} (hmul : B.mul = a • mu)
    (hunit : B.unit = b • u) (hab : a * b = 1) (he : B.e.hom ∈ (EActY).actual) (hmu : mu.hom ∈ (EActY).actual)
    (hu : u.hom ∈ (EActY).actual)
    (ha : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = a)
    (hb : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = b) :
    CellWordCode Y Z B.e mu u where
  s := ((starRingEnd ℂ) a * a)⁻¹
  a := a
  b := b
  laws := ⟨he, hmu, hu, B.e_idem, B.e_adj, RangeFrobenius.mul₀_proj hmul hab, RangeFrobenius.tensor_mul₀ hmul hab,
    RangeFrobenius.unit₀_proj hunit hab, RangeFrobenius.mul₀_assoc_cut hmul hab,
    RangeFrobenius.unit₀_mul_cut hmul hunit hab, RangeFrobenius.mul₀_unit_cut hmul hunit hab,
    RangeFrobenius.mul₀_special hmul hab, RangeFrobenius.mul₀_frobenius_cut hmul hab⟩
  hab := hab
  hs := inv_mul_cancel₀ (mul_ne_zero ((map_ne_zero _).mpr (left_ne_zero_of_mul_eq_one hab))
    (left_ne_zero_of_mul_eq_one hab))
  a_field := ha
  b_field := hb

end CellWordCode

end RNatCell

end SymPlGH.Evaluation.Odd.Record
