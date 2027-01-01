module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passage of a vacuum block through a letter is natural for an action supported on a position (Lemma 15.16)

Lemmas 15.16 and 15.17: the assertions hold at every position individually, and an anchor
supported only at one position gives the conclusion on that position.

An action on the cut of a letter by a position `z` carries the product state to the cut state `z σ = σ z`, not to `σ`: a
state with a left inverse is fixed by the action of `z` only when `z = 1` (`Detectors.eq_one_of_state_ract`,
`Detectors.eq_one_of_state_lact`). The anchor rule on the block of the position (`Realized.natural_of_cutState`)
applies instead, and a passage natural for the lift of an action compresses:

* `Detectors.Alpha.Realized.natural_of_cutCancel`: **the anchor rule at a position `e` with no support of the map**:
  a map carrying the product state to `e` times the product state is natural when its tensor with a letter carrying
  a cup with invertible Gram cut by `e`, followed by the right action of `e`, is actual (Lemma 15.16);
* `Chains.hpf_compress`: **a passage natural for the lift `j^* T j` of an action `T` on the range of an isometry `j`
  compresses to a passage natural for `T`**.

At the cell (`RNatCell`):

* `RNatCell.strand_natural_of_cutState`: the strand of a vacuum lift passes every actual map of words supported on a
  position commuting with the lift range and carrying the states to the cut states;
* `RNatCell.blockPass_hpf_of_cutReading`: **the compression `(D ◁ j) p (j^* ▷ D)` of the reading `p` of the passage of
  the block `b` through a letter `x` of the wire is natural for an action `T` on the range of `j` through `q`**,
  when the lift `(j^* ▷ C) T j` is the reading of such a map of words and the cable of the strand reads as that
  of `p` and `q`.
* `RNatCell.strand_natural_of_posState`, `RNatCell.blockPass_hpf_of_posReading`: the same for a map carrying the
  states to the states cut by a position, with no support assumed (through the cut dual letter).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

universe vA uA v u

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Decision.Spaces.Pair (lact ract ract_natural lact_natural ract_unit lact_unit)

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

end Generic

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Decision.Spaces.Pair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- An endomorphism of the unit before the left factor of a product state moves to the front. -/
theorem state_scalar_tensor {A B : C} (e : 𝟙_ C ⟶ 𝟙_ C) (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B) :
    (λ_ (𝟙_ C)).inv ≫ ((e ≫ a) ⊗ₘ b) = e ≫ (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) := by
  rw [← Category.id_comp b, ← tensorHom_comp_tensorHom, ← Category.assoc, tensorHom_id, unitors_inv_equal,
    ← rightUnitor_inv_naturality, Category.assoc, Category.id_comp]

end SymPlGH.Evaluation.Odd.Detectors.Alpha.Realized

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2
  Notation.HutY_2 Notation.FamY Notation.StrandY_2 Notation.EActY Notation.EDagCY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
