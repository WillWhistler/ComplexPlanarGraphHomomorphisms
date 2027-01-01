module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutOpened
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacuaRecord
public import SymPlGH.Evaluation.Odd.Record.Wire.WireVacua

/-!
# A block cut and the position cut agree on a selected piece (Lemma 15.17)

See Lemma 15.17.

Let the block cuts `Q j` of a host sum to its projection `e`. If, beside a map `T` of the pair word, the action `M`
of the host after every block cut other than `Q i` is zero, and the action after the cut `K` is the action after
`e`, then the actions after `Q i` and after `K` agree beside `T` (`RecordDatum.blockCut_agree_left`); the same holds
after the action followed by `T` (`blockCut_agree_left_after`), and for right actions (`blockCut_agree_right`,
`blockCut_agree_right_after`). The copy cuts by states summing to the unit sum to the projection
(`RecordDatum.sum_copyCutO_eq`); for a vacuum whose block cuts are the copy cuts by states summing to its unit,
the block cuts sum to its projection (`RecordDatum.RecordVacua.sum_Q_eq_e`); for a host of a cell whose block cuts are copy cuts by states summing to the unit at every position, the block cuts sum to
the projection at every position (`RecordDatum.WireCell.sum_Q_eq_e`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {ι : Type} [Fintype ι] {h z : List (Fin R.letters)}

/-- **The block cut of a selected piece acts as the position cut beside the piece.** -/
theorem blockCut_agree_left (M : R.OMap (h ++ z) z) (Q : ι → R.OMap h h) {e K : R.OMap h h} (T : R.OMap z z)
    (i : ι) (hsum : ∑ j, Q j = e) (hb : ∀ j, j ≠ i → ocomp laws M (otensor laws (Q j) T) = 0)
    (hc : ocomp laws M (otensor laws K T) = ocomp laws M (otensor laws e T)) :
    ocomp laws M (otensor laws (Q i) T) = ocomp laws M (otensor laws K T) := by
  rw [hc, ← hsum, otensor_sum_left, ocomp_sum_right,
    Finset.sum_eq_single i (fun j _ hj => hb j hj) (fun h' => absurd (Finset.mem_univ i) h')]

/-- **The block cut of a selected piece acts as the position cut before the piece.** -/
theorem blockCut_agree_left_after (M : R.OMap (h ++ z) z) (Q : ι → R.OMap h h) {e K : R.OMap h h} (T : R.OMap z z)
    (i : ι) (hsum : ∑ j, Q j = e)
    (hb : ∀ j, j ≠ i → ocomp laws T (ocomp laws M (otensor laws (Q j) (oid laws z))) = 0)
    (hc : ocomp laws T (ocomp laws M (otensor laws K (oid laws z))) =
      ocomp laws T (ocomp laws M (otensor laws e (oid laws z)))) :
    ocomp laws T (ocomp laws M (otensor laws (Q i) (oid laws z))) =
      ocomp laws T (ocomp laws M (otensor laws K (oid laws z))) := by
  rw [hc, ← hsum, otensor_sum_left, ocomp_sum_right, ocomp_sum_right,
    Finset.sum_eq_single i (fun j _ hj => hb j hj) (fun h' => absurd (Finset.mem_univ i) h')]

/-- **The block cut of a selected piece acts as the position cut beside the piece**, for right actions. -/
theorem blockCut_agree_right (M : R.OMap (z ++ h) z) (Q : ι → R.OMap h h) {e K : R.OMap h h} (T : R.OMap z z)
    (i : ι) (hsum : ∑ j, Q j = e) (hb : ∀ j, j ≠ i → ocomp laws M (otensor laws T (Q j)) = 0)
    (hc : ocomp laws M (otensor laws T K) = ocomp laws M (otensor laws T e)) :
    ocomp laws M (otensor laws T (Q i)) = ocomp laws M (otensor laws T K) := by
  rw [hc, ← hsum, otensor_sum_right, ocomp_sum_right,
    Finset.sum_eq_single i (fun j _ hj => hb j hj) (fun h' => absurd (Finset.mem_univ i) h')]

/-- **The block cut of a selected piece acts as the position cut before the piece**, for right actions. -/
theorem blockCut_agree_right_after (M : R.OMap (z ++ h) z) (Q : ι → R.OMap h h) {e K : R.OMap h h}
    (T : R.OMap z z) (i : ι) (hsum : ∑ j, Q j = e)
    (hb : ∀ j, j ≠ i → ocomp laws T (ocomp laws M (otensor laws (oid laws z) (Q j))) = 0)
    (hc : ocomp laws T (ocomp laws M (otensor laws (oid laws z) K)) =
      ocomp laws T (ocomp laws M (otensor laws (oid laws z) e))) :
    ocomp laws T (ocomp laws M (otensor laws (oid laws z) (Q i))) =
      ocomp laws T (ocomp laws M (otensor laws (oid laws z) K)) := by
  rw [hc, ← hsum, otensor_sum_right, ocomp_sum_right, ocomp_sum_right,
    Finset.sum_eq_single i (fun j _ hj => hb j hj) (fun h' => absurd (Finset.mem_univ i) h')]

/-- **The copy cuts by states summing to the unit sum to the projection of the host**: when `∑ i c i = u` and the
cut by `u` is the projection `e` (the unit law of the product). -/
theorem sum_copyCutO_eq (mul : R.OMap (h ++ h) h) (c : ι → R.OMap [] h) {u : R.OMap [] h} {e : R.OMap h h}
    (hsum : ∑ i, c i = u) (hu : copyCutO laws mul u = e) : ∑ i, copyCutO laws mul (c i) = e := by
  unfold copyCutO at hu ⊢
  rw [← ocomp_sum_right, ← otensor_sum_left, hsum, hu]

namespace RecordVacua

variable {X : RecordVacua laws}

/-- **The cut by the unit of a vacuum is its projection** (the unit law of the product). -/
theorem copyCutO_unit_eq_e (hX : X.RecordLaws) (v : X.V) : copyCutO laws (X.mul v) (X.unit v) = X.e v :=
  wordRd_injective laws (obimod_copyCutO (X.obimod_mul v) (X.obimod_unit v)) (X.obimod_e v) (by
    rw [wordRd_copyCutO (X.obimod_mul v) (X.obimod_unit v)]
    exact hX.unit_mul v)


/-- **The block cuts sum to the projection** when they are the copy cuts by states summing to the unit (Lemma 15.17:
the copies of the centre sum to the unit of the host). -/
theorem sum_Q_eq_e (hX : X.RecordLaws) (v : X.V) [Fintype (X.ι v)] (c : X.ι v → R.OMap [] (X.host v))
    (hQ : ∀ i, X.Q v i = copyCutO laws (X.mul v) (c i)) (hsum : ∑ i, c i = X.unit v) : ∑ i, X.Q v i = X.e v := by
  simp only [hQ]
  exact sum_copyCutO_eq (X.mul v) c hsum (copyCutO_unit_eq_e hX v)


end RecordVacua

/-- **The block cuts of the host of a cell sum to its projection at every position**, when they are the copy cuts by
states summing to the unit (for a host built along a slot orbit, `c := O.copyAt laws A c₀` with `SlotOrbit.sum_copyAt`
and `hQ := fun _ _ => rfl`). -/
theorem WireCell.sum_Q_eq_e (C : WireCell laws) (hL : C.Laws) [Fintype C.ι] (c : C.V → C.ι → R.OMap [] C.host)
    (hQ : ∀ v i, C.Q v i = copyCutO laws (C.mul v) (c v i)) (hsum : ∀ v, ∑ i, c v i = C.unit v) (v : C.V) :
    ∑ i, C.Q v i = C.e v := by
  simp only [hQ]
  exact sum_copyCutO_eq (C.mul v) (c v) (hsum v) (RecordVacua.copyCutO_unit_eq_e (X := C.vacua) (C.record_laws hL) v)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
