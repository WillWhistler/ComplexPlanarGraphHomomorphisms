module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutPositions
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPieceCut
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSlotCovariance

/-!
# The copies of the centre at a position sum to the unit at the position (Section 15)

See Section 15.

The readings of opened bimodule maps are additive
(`wordRd_finset_sum`). So when the copies of the centre at the base sum to the unit, the copies at every position of
the slot orbit, the twists of the copies with the labels moved back to the base, sum to the unit at the position
(`SlotOrbit.sum_copyAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

variable {laws} in
/-- **The reading of a finite sum of bimodule maps is the sum of the readings.** -/
theorem wordRd_finset_sum {ι : Type} (s : Finset ι) {u v : List (Fin R.letters)} (f : ι → R.OMap u v)
    (hf : ∀ i, R.OBimod laws (f i)) : wordRd laws (∑ i ∈ s, f i) = ∑ i ∈ s, wordRd laws (f i) := by
  rw [wordRd_eq laws (obimod_finset_sum s f hf)]
  unfold wordHom
  rw [openedHom_finset_sum s f hf]
  exact Finset.sum_congr rfl fun i _ => (wordRd_eq laws (hf i)).symm

namespace SlotOrbit

variable (O : SlotOrbit R) {ι : Type} (A : LabelAction R ι)

/-- The move of the labels by a slot permutation, as a permutation of the labels. -/
def labelEquiv (g : R.Perms) : ι ≃ ι where
  toFun := A.act g
  invFun := A.act g⁻¹
  left_inv i := by rw [← A.act_mul, inv_mul_cancel, A.act_one]
  right_inv i := by rw [← A.act_mul, mul_inv_cancel, A.act_one]

/-- **The copies at a position sum to the unit at the position** (Section 15) when the copies at the base
sum to the unit. -/
theorem sum_copyAt [Fintype ι] {w : List (Fin R.letters)} {c : ι → R.OMap [] w} {unit : R.OMap [] w}
    (hc : ∑ i, c i = unit) (p : O.V) : ∑ i, O.copyAt laws A c p i = O.mapAt laws unit p := by
  unfold copyAt mapAt
  rw [← hc, otwist_finset_sum]
  exact Fintype.sum_equiv (labelEquiv A (O.shift p)⁻¹) _ _ fun _ => rfl

end SlotOrbit

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
