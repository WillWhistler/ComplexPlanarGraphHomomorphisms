module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws

/-!
# The copy cuts at the positions of an orbit of slots (Section 15)

Lemma 15.16 (the sum over the position pairs `c` of the transported `X^c`), Lemma 13.27 (the slot
arrows move the maps between the slot translates), Lemma 15.17.

An orbit of positions under the slot permutations (`SlotOrbit`: an action of the slot permutations with a base position
and, for each position, a slot permutation carrying the base to it) carries the data of a vacuum at the base to every
position by the slot twist of the permutation of that position. The copies at the base are labelled by a set with an
action of the slot permutations (the slots of the sort of the centre), and the copy of label `i` at the position `v`
is the twist of the copy of the label moved back to the base (`SlotOrbit.copyAt`, with its support `SlotOrbit.suppAt`
and copy cut `SlotOrbit.cutAt`).

* `SlotOrbit.copyCutData_at`: the laws of the copies hold at every position;
* `SlotOrbit.otwist_cutAt`, `SlotOrbit.slotAction_suppAt`: when the permutations fixing the base fix the product of the
  vacuum and move the copies and the supports with their labels, the slot twists move the copy cuts and the supports
  with the positions and the labels (`WireCell.slot_Q`, `WireCell.slot_s`);
* `pairOrbit`: the positions of a pair of slots of two distinct sorts, the base pair moved by the two transpositions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (R) in
/-- **An orbit of positions under the slot permutations**: an action with a base position and, for each position, a
slot permutation carrying the base to it. -/
structure SlotOrbit where
  /-- The positions. -/
  V : Type
  /-- The action of the slot permutations. -/
  act : R.Perms → V → V
  act_one : ∀ v, act 1 v = v
  act_mul : ∀ g h v, act (g * h) v = act g (act h v)
  /-- The base position. -/
  base : V
  /-- The slot permutation of a position, carrying the base to it. -/
  shift : V → R.Perms
  shift_base : ∀ v, act (shift v) base = v

variable (R) in
/-- **An action of the slot permutations on labels.** -/
structure LabelAction (ι : Type) where
  /-- The move of a label. -/
  act : R.Perms → ι → ι
  act_one : ∀ i, act 1 i = i
  act_mul : ∀ g h i, act (g * h) i = act g (act h i)

namespace SlotOrbit

variable (O : SlotOrbit R) {ι : Type} (A : LabelAction R ι)

/-- Acting by `g⁻¹` after `g` gives back the position. -/
theorem act_inv_act (g : R.Perms) (v : O.V) : O.act g⁻¹ (O.act g v) = v := by
  rw [← O.act_mul, inv_mul_cancel, O.act_one]

/-- Acting by `g` after `g⁻¹` gives back the position. -/
theorem act_act_inv (g : R.Perms) (v : O.V) : O.act g (O.act g⁻¹ v) = v := by
  rw [← O.act_mul, mul_inv_cancel, O.act_one]

/-- Acting by `g⁻¹` after `g` gives back the label. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.RecordDatum.LabelAction.act_inv_act (g : R.Perms) (i : ι) :
    A.act g⁻¹ (A.act g i) = i := by
  rw [← A.act_mul, inv_mul_cancel, A.act_one]

/-- Acting by `g` after `g⁻¹` gives back the label. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.RecordDatum.LabelAction.act_act_inv (g : R.Perms) (i : ι) :
    A.act g (A.act g⁻¹ i) = i := by
  rw [← A.act_mul, mul_inv_cancel, A.act_one]

/-- The permutation carrying the base to `v` and back from the moved position fixes the base. -/
theorem stab_fix (g : R.Perms) (v : O.V) :
    O.act ((O.shift (O.act g v))⁻¹ * g * O.shift v) O.base = O.base := by
  rw [O.act_mul, O.act_mul, O.shift_base]
  have h := O.act_inv_act (O.shift (O.act g v)) O.base
  rwa [O.shift_base] at h

variable (laws) in
/-- **The map at a position**: the twist of the map at the base by the permutation of the position. -/
def mapAt {u v : List (Fin R.letters)} (f : R.OMap u v) (p : O.V) : R.OMap u v := otwist laws (O.shift p) f

variable (laws) in
/-- **The copy of a label at a position**: the twist of the copy at the label moved back to the base. -/
def copyAt {w : List (Fin R.letters)} (c : ι → R.OMap [] w) (p : O.V) (i : ι) : R.OMap [] w :=
  otwist laws (O.shift p) (c (A.act (O.shift p)⁻¹ i))

/-- **The support of a label at a position.** -/
def suppAt (s : ι → R.Reg → L.K) (p : O.V) (i : ι) : R.Reg → L.K :=
  R.slotAction (O.shift p) *ᵥ s (A.act (O.shift p)⁻¹ i)

variable (laws) in
/-- **The copy cut of a label at a position.** -/
def cutAt {w : List (Fin R.letters)} (mul : R.OMap (w ++ w) w) (c : ι → R.OMap [] w) (p : O.V) (i : ι) :
    R.OMap w w :=
  copyCutO laws (O.mapAt laws mul p) (O.copyAt laws A c p i)

variable {w : List (Fin R.letters)} {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
  {X : R.OMap (w ++ w) (w ++ w)} {b : ℕ} {c : ι → R.OMap [] w} {s : ι → R.Reg → L.K}

/-- **The laws of the copies hold at every position.** -/
theorem copyCutData_at (hd : ∀ i, CopyCutData laws e mul unit X b (c i) (s i)) (he : R.OBimod laws e)
    (hm : R.OBimod laws mul) (hu : R.OBimod laws unit) (hX : R.OBimod laws X) (p : O.V) (i : ι) :
    CopyCutData laws (O.mapAt laws e p) (O.mapAt laws mul p) (O.mapAt laws unit p) (O.mapAt laws X p) b
      (O.copyAt laws A c p i) (O.suppAt A s p i) :=
  (hd _).twist (O.shift p) he hm hu hX

/-- The twist of the twist of a left linear map. -/
theorem otwist_mapAt_stab {u v : List (Fin R.letters)} {f : R.OMap u v}
    (hstab : ∀ k, O.act k O.base = O.base → otwist laws k f = f) (g : R.Perms) (p : O.V) :
    otwist laws g (O.mapAt laws f p) = O.mapAt laws f (O.act g p) := by
  unfold mapAt
  set k := (O.shift (O.act g p))⁻¹ * g * O.shift p
  have hk : g * O.shift p = O.shift (O.act g p) * k := by
    simp only [k, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [← otwist_mul, hk, otwist_mul, hstab k (O.stab_fix g p)]

/-- **The slot twists move the copy cuts with the positions and the labels** (`WireCell.slot_Q`), when the
permutations fixing the base fix the product and move the copies with their labels. -/
theorem otwist_cutAt (hm : R.OBimod laws mul)
    (hstabm : ∀ k, O.act k O.base = O.base → otwist laws k mul = mul)
    (hstabc : ∀ k, O.act k O.base = O.base → ∀ j, otwist laws k (c j) = c (A.act k j)) (g : R.Perms) (p : O.V)
    (i : ι) : otwist laws g (O.cutAt laws A mul c p i) = O.cutAt laws A mul c (O.act g p) (A.act g i) := by
  unfold cutAt
  rw [otwist_copyCutO g (show R.LeftLinear (O.mapAt laws mul p) from (obimod_otwist laws _ hm).1),
    O.otwist_mapAt_stab hstabm g p]
  congr 1
  unfold copyAt
  set k := (O.shift (O.act g p))⁻¹ * g * O.shift p
  have hk : g * O.shift p = O.shift (O.act g p) * k := by
    simp only [k, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [← otwist_mul, hk, otwist_mul, hstabc k (O.stab_fix g p)]
  congr 2
  simp only [k, ← A.act_mul, mul_assoc, mul_inv_cancel, mul_one]

/-- **The slot actions move the supports with the positions and the labels** (`WireCell.slot_s`), when the
permutations fixing the base move the supports with their labels. -/
theorem slotAction_suppAt (hR : R.Laws)
    (hstabs : ∀ k, O.act k O.base = O.base → ∀ j, R.slotAction k *ᵥ s j = s (A.act k j))
    (g : R.Perms) (p : O.V) (i : ι) :
    R.slotAction g *ᵥ O.suppAt A s p i = O.suppAt A s (O.act g p) (A.act g i) := by
  unfold suppAt
  set k := (O.shift (O.act g p))⁻¹ * g * O.shift p
  have hk : g * O.shift p = O.shift (O.act g p) * k := by
    simp only [k, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [Matrix.mulVec_mulVec, ← hR.slotAction_mul, hk, hR.slotAction_mul, ← Matrix.mulVec_mulVec,
    hstabs k (O.stab_fix g p)]
  congr 2
  simp only [k, ← A.act_mul, mul_assoc, mul_inv_cancel, mul_one]

/-- **Every position and pair of labels is moved from one** (`WireCell.slot_surj`). -/
theorem act_surj (g : R.Perms) (p' : O.V) (i' j' : ι) :
    ∃ (p : O.V) (i j : ι), O.act g p = p' ∧ A.act g i = i' ∧ A.act g j = j' :=
  ⟨O.act g⁻¹ p', A.act g⁻¹ i', A.act g⁻¹ j', O.act_act_inv g p', A.act_act_inv g i', A.act_act_inv g j'⟩

end SlotOrbit

/-! ### The positions of a pair of slots and the labels of the slots of a sort -/

/-- **The positions of a pair of slots of two distinct sorts** (Lemma 15.17, the position pairs): the pairs of slots,
moved by the slot permutations, with the base pair moved to a pair by the two transpositions. -/
def pairOrbit (sF sT : R.sorts) (hFT : sF ≠ sT) (l₀ : Fin (R.slots sF)) (r₀ : Fin (R.slots sT)) : SlotOrbit R where
  V := Fin (R.slots sF) × Fin (R.slots sT)
  act g v := (g sF v.1, g sT v.2)
  act_one _ := rfl
  act_mul _ _ _ := rfl
  base := (l₀, r₀)
  shift v := Function.update (Function.update (1 : R.Perms) sF (Equiv.swap l₀ v.1)) sT (Equiv.swap r₀ v.2)
  shift_base v := by
    refine Prod.ext ?_ ?_
    · show (Function.update (Function.update (1 : R.Perms) sF (Equiv.swap l₀ v.1)) sT (Equiv.swap r₀ v.2)) sF l₀ =
        v.1
      rw [Function.update_of_ne hFT, Function.update_self, Equiv.swap_apply_left]
    · show (Function.update (Function.update (1 : R.Perms) sF (Equiv.swap l₀ v.1)) sT (Equiv.swap r₀ v.2)) sT r₀ =
        v.2
      rw [Function.update_self, Equiv.swap_apply_left]

/-- **The labels of the slots of a sort**, moved by the slot permutations at the sort. -/
def sortLabels (zs : R.sorts) : LabelAction R (Fin (R.slots zs)) where
  act g i := g zs i
  act_one _ := rfl
  act_mul _ _ _ := rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
