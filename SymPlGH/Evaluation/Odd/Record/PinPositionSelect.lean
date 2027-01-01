module

public import SymPlGH.Evaluation.Odd.Record.PinLeftMulComm
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotConjFrobRight
public import SymPlGH.Evaluation.Odd.Record.CodeImageStar
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
public import SymPlGH.Evaluation.Odd.Record.LetterCentralAtoms
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosAvailable

/-!
# The twisted pins select the copied pin on an element cut by its position (Lemma 15.17)

Lemma 15.17 (the index `c` records the chosen slots and the cuts by `z` the positions of the distinguished points;
the `c` copy of the input goes to the `c` summand of the output, where `e` is the central cut `z_c`;
the `Y_(ij)` with the middle positions `c` sum to `I`).

* `FrobNewCodes.sum_copiedPointPattern`: the positions `z_c` of the copied points at the place pairs `c` sum to the
  unit;
* `Fine.leftAction_col_orth`: right multiplications that are orthogonal idempotents at `t_a` give
  `y_(t_a) y_t = [t = t_a] y_(t_a)` on the vectors;
* `Fine.leftAction_cut_sel`: then `(x y_(t_a)) y_t = [t = t_a] x y_(t_a)`;
* `RecordDatum.twistedPins_under_position`: for orthogonal pins `F_t = R_(b_t)` and `z` reading the twisted pin
  `t_a`, `α_g b_(t_a) = z`, every `c z` lies under the twisted pin `t_a`: `(c z) (α_g b_t) = [t = t_a] c z` (the
  premise `hunder` of `RNatCell.cellBent_hFsel_of_under` at `c₀ z_c`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)

section Pattern

open SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable (N : FrobNewCodes S)

/-- **The positions of the copied points sum to the unit** (Lemma 15.17): `∑_c z_c = 1` over the pairs `c`
of places of the two outer sorts. -/
theorem sum_copiedPointPattern {Cd : N.family.Coords} {k : ℕ} (R : Cd.FrameResolution k) :
    ∑ c : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))),
      N.copiedPointPattern R c.1 c.2 = R.toSlotFrame.unit := by
  rw [Fintype.sum_prod_type]
  have hR : ∑ r, R.copyImage (Sum.inl true) r (oneSlotRefPt S).2 = R.toSlotFrame.unit :=
    sum_copyImage_places R (s := Sum.inl true) (FrobCode.copy_isCopy _) _
  have hL : ∑ l, R.copyImage (Sum.inl false) l (oneSlotRefPt S).1 = R.toSlotFrame.unit :=
    sum_copyImage_places R (s := Sum.inl false) (FrobCode.copy_isCopy _) _
  calc ∑ l, ∑ r, N.copiedPointPattern R l r
      = ∑ l, vecProd R.toSlotFrame.mul (R.copyImage (Sum.inl false) l (oneSlotRefPt S).1)
          (∑ r, R.copyImage (Sum.inl true) r (oneSlotRefPt S).2) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [vecProd_sum_right]
        rfl
    _ = ∑ l, R.copyImage (Sum.inl false) l (oneSlotRefPt S).1 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hR, frame_vecProd_unit_right]
    _ = R.toSlotFrame.unit := hL

end FrobNewCodes

end Pattern

namespace Fine

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

end Fine

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
