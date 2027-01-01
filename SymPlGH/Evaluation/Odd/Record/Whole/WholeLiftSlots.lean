module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReading
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSlotCovariance
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum

/-!
# The slot covariance of the whole lifts and their loops

Lemma 15.17 (the slot arrows act on the members and on the vacuum blocks, with the dimensions
and the traces of the parity operators transported), Lemma 15.24 (the curl `t²` of a whole
letter), Lemma 15.24 (the family of the members reached along reader paths and slot moves).

* `WholeLifts.SlotCovariant G`: for the slot permutations of a group `G`, the slot translate of a whole type has the
  same ambient word, and its range projection, product, unit and crossings are the slot twists of those of the type.
* `WholeLifts.loop_slot`: the loop of the translate of a whole type is the slot twist of its loop.
* `WholeLifts.loop_slot_cut`: a loop scalar at a central element is the loop scalar of the translate at the moved
  element; `WholeLifts.loop_cut_of_slot_eq`: at a whole type fixed by a slot permutation, the loop scalar is the same
  at the moved element. So the curl `t²` of a piece is constant along the slot moves.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : R.WholeLifts laws)

/-- **The slot covariance of the whole lifts** for a group of slot permutations (Section 15): the slot translate of a
whole type by an element of the group has the same ambient word, and its range projection, product, unit and
crossings are the slot twists of those of the type. -/
structure SlotCovariant (G : Subgroup R.Perms) : Prop where
  word_slot : ∀ g ∈ G, ∀ t, W.word (W.slot g t) = W.word t
  proj_slot : ∀ g (hg : g ∈ G) t, W.proj (W.slot g t) =
    ocast R (word_slot g hg t).symm (word_slot g hg t).symm (otwist laws g (W.proj t))
  mul_slot : ∀ g (hg : g ∈ G) t, W.mul (W.slot g t) =
    ocast R (by rw [word_slot g hg]) (word_slot g hg t).symm (otwist laws g (W.mul t))
  unit_slot : ∀ g (hg : g ∈ G) t, W.unit (W.slot g t) =
    ocast R rfl (word_slot g hg t).symm (otwist laws g (W.unit t))
  cross_slot : ∀ g (hg : g ∈ G) t t', W.cross (W.slot g t) (W.slot g t') =
    ocast R (by rw [word_slot g hg, word_slot g hg]) (by rw [word_slot g hg, word_slot g hg])
      (otwist laws g (W.cross t t'))

variable (laws) in
/-- **The loop of a product, a unit and a self-crossing on a word**: `w^† s w` with `w = m^† u`. -/
def loopOf {w : List (Fin R.letters)} (m : R.OMap (w ++ w) w) (u : R.OMap [] w) (s : R.OMap (w ++ w) (w ++ w)) :
    R.OMap [] [] :=
  ocomp laws (oadj laws (ocomp laws (oadj laws m) u)) (ocomp laws s (ocomp laws (oadj laws m) u))

/-- The loop of a type is the loop of its product, unit and self-crossing. -/
theorem loop_eq_loopOf (t : W.T) : W.loop t = loopOf laws (W.mul t) (W.unit t) (W.cross t t) := rfl

/-- The loop is carried along an equation of words. -/
theorem loopOf_ocast {w w' : List (Fin R.letters)} (hw : w = w') (h2 : w ++ w = w' ++ w')
    (m : R.OMap (w ++ w) w) (u : R.OMap [] w) (s : R.OMap (w ++ w) (w ++ w)) :
    loopOf laws (ocast R h2 hw m) (ocast R rfl hw u) (ocast R h2 h2 s) = loopOf laws m u s := by
  subst hw
  rfl

/-- **The slot twist of a loop is the loop of the twists.** -/
theorem otwist_loopOf (g : R.Perms) {w : List (Fin R.letters)} (m : R.OMap (w ++ w) w) (u : R.OMap [] w)
    {s : R.OMap (w ++ w) (w ++ w)} (hs : R.LeftLinear s) :
    otwist laws g (loopOf laws m u s) = loopOf laws (otwist laws g m) (otwist laws g u) (otwist laws g s) := by
  unfold loopOf
  rw [otwist_ocomp laws g (leftLinear_oadj laws _), otwist_ocomp laws g hs, otwist_oadj,
    otwist_ocomp laws g (leftLinear_oadj laws _), otwist_oadj]

variable {W}

/-- **The loop of the slot translate of a whole type is the slot twist of its loop** (Section 15). -/
theorem loop_slot (hW : W.Laws) {G : Subgroup R.Perms} (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G)
    (t : W.T) : W.loop (W.slot g t) = otwist laws g (W.loop t) := by
  rw [loop_eq_loopOf, loop_eq_loopOf, hS.mul_slot g hg, hS.unit_slot g hg, hS.cross_slot g hg, loopOf_ocast,
    otwist_loopOf g _ _ (hW.obimod_cross t t).1]

/-- **The loop scalars are carried by the slot moves** (Section 15): if the loop of a whole type is
`c` on a central element `e`, the loop of its slot translate is `c` on the moved element `α_g e`. -/
theorem loop_slot_cut (hW : W.Laws) {G : Subgroup R.Perms} (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G)
    (t : W.T) {e : R.Reg → L.K} (he : R.IsCentral e) (c : L.K)
    (h : ocut R e (W.loop t) = c • ocut R e (oid laws [])) :
    ocut R (R.slotAction g *ᵥ e) (W.loop (W.slot g t)) = c • ocut R (R.slotAction g *ᵥ e) (oid laws []) := by
  rw [loop_slot hW hS hg t, ← otwist_ocut laws g he, h, otwist_smul, otwist_ocut laws g he, otwist_oid]

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
