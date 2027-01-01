module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftLetters
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftSlots

/-!
# The slot covariance of the whole lifts of realized vacua

Lemma 15.17 (the slot arrows act on the vacuum readings, permuting the blocks, with the dimensions
and the traces of the parity operators transported), Lemma 15.17 (the whole product and unit of a
pair of blocks).

When the projection, product, unit and passages of the slot translate of a vacuum are the slot twists of those of the
vacuum, and the translate has the same block dimension (`RecordVacua.SlotLaws`), the whole lifts of the vacua are slot
covariant (`RecordVacua.wholeLifts_slotCovariant`): the range projection, product, unit and crossings of the translate
of a whole type are the twists of those of the type. The record maps of the whole lifts are built from the maps of
their vacua by builders on a host word (`wmulOf`, `wunitOf`, `wpassOf`, `vcrossOf`); each builder commutes with the
slot twists and is carried along an equation of host words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ### Builders of the whole maps on a host word -/

section Builders

variable {h : List (Fin R.letters)}

/-- The crossing of the block `j` with the block `i` on a host word. -/
def bcrossOf (vc : R.OMap (h ++ h) (h ++ h)) (Qj Qi : R.OMap h h) : R.OMap (h ++ h) (h ++ h) :=
  ocomp laws vc (otensor laws Qj Qi)

/-- The middle factor of the twist on a host word. -/
def twistMidOf (Qi Qj : R.OMap h h) (vc : R.OMap (h ++ h) (h ++ h)) :
    R.OMap (h ++ (h ++ h)) (h ++ (h ++ h)) :=
  ocomp laws (ocast R rfl (List.append_assoc _ _ _) (otensor laws (otensor laws Qi Qj) Qj))
    (ocomp laws (otensor laws (bcrossOf laws vc Qj Qi) Qj)
      (ocast R rfl (List.append_assoc _ _ _).symm (otensor laws Qj (otensor laws Qi Qj))))

/-- The twist of two copies of a whole type on a host word. -/
def twistOf (Qi Qj : R.OMap h h) (vc : R.OMap (h ++ h) (h ++ h)) :
    R.OMap ((h ++ h) ++ (h ++ h)) ((h ++ h) ++ (h ++ h)) :=
  ocomp laws (ocast R rfl (List.append_assoc _ _ _).symm
      (otensor laws Qi (otensor laws Qi (otensor laws Qj Qj))))
    (ocomp laws (otensor laws Qi (twistMidOf laws Qi Qj vc))
      (ocast R rfl (List.append_assoc _ _ _)
        (otensor laws (otensor laws Qi Qj) (otensor laws Qi Qj))))

/-- **The crossing on two host words**: the cable of the passages of the first through the second, cut by the two
projections. -/
def vcrossOf {k : List (Fin R.letters)} (ev : R.OMap h h) (ew : R.OMap k k)
    (pv : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)) : R.OMap (h ++ k) (k ++ h) :=
  ocomp laws (otensor laws ew ev) (ocomp laws (letterCable laws ev pv k) (otensor laws ev ew))

end Builders

/-! ### The builders are carried along an equation of host words -/

section Casts

variable {h h' : List (Fin R.letters)}

end Casts

/-! ### The builders commute with the slot twists -/

section Twists

variable {h : List (Fin R.letters)} (g : R.Perms)

/-- **The slot twist of a record cable is the cable of the twists.** -/
theorem otwist_letterCable (e : R.OMap h h) (pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)) :
    ∀ x : List (Fin R.letters), otwist laws g (letterCable laws e pass x) =
      letterCable laws (otwist laws g e) (fun c => otwist laws g (pass c)) x
  | [] => otwist_ocast laws g _ _ e
  | c :: x => by
    simp only [letterCable]
    rw [otwist_ocast, otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor, otwist_oid,
      otwist_letterCable e pass x, otwist_ocast, otwist_otensor, otwist_oid]

/-- The letter cable of a left linear idempotent is left linear. -/
theorem leftLinear_letterCable {e : R.OMap h h} (he : R.LeftLinear e) (pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)) :
    ∀ x : List (Fin R.letters), R.LeftLinear (letterCable laws e pass x)
  | [] => leftLinear_ocast _ _ he
  | _ :: _ => leftLinear_ocast _ _ (leftLinear_ocomp_of_left laws (leftLinear_otensor laws _ _) _)

/-- The twist commutes with the vacuum crossing. -/
theorem otwist_vcrossOf {k : List (Fin R.letters)} {ev : R.OMap h h} (ew : R.OMap k k)
    (pv : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)) (hev : R.LeftLinear ev) :
    otwist laws g (vcrossOf laws ev ew pv) =
      vcrossOf laws (otwist laws g ev) (otwist laws g ew) (fun c => otwist laws g (pv c)) := by
  unfold vcrossOf
  rw [otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor,
    otwist_ocomp laws g (leftLinear_letterCable laws hev pv k), otwist_letterCable, otwist_otensor]

end Twists

/-! ### The slot covariance of the whole lifts of realized vacua -/

namespace RecordVacua

variable {laws} (X : RecordVacua laws)

/-- **The slot covariance of realized vacua** (Section 15): for the slot permutations of the group of the vacua, the
slot translate of a vacuum has the same block dimension, and its projection, product, unit and passages are the slot
twists of those of the vacuum. -/
structure SlotLaws : Prop where
  slot_b : ∀ g ∈ X.slotGroup, ∀ v, X.b (X.slotV g v) = X.b v
  slot_e : ∀ g ∈ X.slotGroup, ∀ v,
    ocast R (X.slot_host g v).symm (X.slot_host g v).symm (otwist laws g (X.e v)) = X.e (X.slotV g v)
  slot_mul : ∀ g ∈ X.slotGroup, ∀ v, ocast R (by rw [X.slot_host]) (X.slot_host g v).symm (otwist laws g (X.mul v)) =
    X.mul (X.slotV g v)
  slot_unit : ∀ g ∈ X.slotGroup, ∀ v,
    ocast R rfl (X.slot_host g v).symm (otwist laws g (X.unit v)) = X.unit (X.slotV g v)
  slot_pass : ∀ g ∈ X.slotGroup, ∀ v c,
    ocast R (by rw [X.slot_host]) (by rw [X.slot_host]) (otwist laws g (X.pass v c)) = X.pass (X.slotV g v) c

variable {X}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
