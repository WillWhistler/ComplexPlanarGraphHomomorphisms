module

public import SymPlGH.Problem.Measured.MeasuredThetaCyclicOrder
public import SymPlGH.Source.MeasuredRoutedChordOrder

/-!
# Compare measured port triples to the printed rotation

A cyclic shift of the sorted ranks preserves oriented triples.
A reflected rank reverses their order. The omitted circle point
can occur in any of the three gaps.
-/

@[expose] public section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom PlanarHom.CirclePoleChart SymPlGH.Source SymPlGH.Source.Permutation

variable {n : ℕ}

private theorem cyclicHeightOrder_sorted_iff (sorted : Fin n → ℝ) (increasing : StrictMono sorted)
    (a b c : Fin n) :
    CyclicHeightOrder (sorted a) (sorted b) (sorted c) ↔ CyclicPortBetween a c b := by
  unfold CyclicHeightOrder CyclicPortBetween
  simp only [increasing.lt_iff_lt,Fin.lt_def]
  omega

/-- A forward measured row has the literal cyclic order of the
three printed ports. -/
theorem cyclicHeightOrder_rank_forward (f : Fin n → Fin n)
    (forward : Function.Semiconj f (finRotate n) (finRotate n))
    (sorted : Fin n → ℝ) (increasing : StrictMono sorted) (a b c : Fin n) :
    CyclicHeightOrder (sorted (f a)) (sorted (f b)) (sorted (f c)) ↔ CyclicPortBetween a c b := by
  rw [cyclicHeightOrder_sorted_iff sorted increasing]
  have centred := (cyclicPortBetween_shift_iff (f ⟨0,a.pos⟩) (f a) (f c) (f b)).symm
  simpa only [cyclicPortShift_rank_of_commutes f a.pos forward] using centred

/-- A reverse measured row has the opposite cyclic order of the
three printed ports. -/
theorem cyclicHeightOrder_rank_backward (f : Fin n → Fin n)
    (backward : Function.Semiconj f (finRotate n) (finRotate n).symm)
    (sorted : Fin n → ℝ) (increasing : StrictMono sorted) (a b c : Fin n) :
    CyclicHeightOrder (sorted (f a)) (sorted (f b)) (sorted (f c)) ↔ CyclicPortBetween a b c := by
  let reverse (i : Fin n) : Fin n := (f i).rev
  have step : Function.Semiconj reverse (finRotate n) (finRotate n) := by
    intro i
    change (f (finRotate n i)).rev = _
    rw [backward i]
    have twice := congrArg Fin.rev (finRotate_symm_apply_rev n (f i).rev)
    simpa only [Fin.rev_rev,reverse] using twice
  have reflected (x y z : Fin n) : CyclicPortBetween x z y ↔ CyclicPortBetween x.rev y.rev z.rev := by
    simp only [CyclicPortBetween,Fin.val_rev]
    have hx := x.isLt
    have hy := y.isLt
    have hz := z.isLt
    omega
  rw [cyclicHeightOrder_sorted_iff sorted increasing,reflected]
  exact (cyclicHeightOrder_sorted_iff sorted increasing _ _ _).symm.trans
    (cyclicHeightOrder_rank_forward reverse step sorted increasing a c b)

end SymPlGH.Bridge.RotationWheel
