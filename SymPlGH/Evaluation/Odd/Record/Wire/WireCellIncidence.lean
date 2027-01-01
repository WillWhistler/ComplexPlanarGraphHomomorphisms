module

public import SymPlGH.Evaluation.Odd.Record.Instances.TrivialVacua

/-!
# The incidence of the host of the cell

Lemmas 15.16 and 15.17.

The host of the cell at the whole reference has one incidence, the unit (`unitIncZ`): the unit is a central
self-adjoint idempotent acting equally on both sides of every letter, every slot permutation fixes it, and the slot
moves of the incidence are the identity (`unitSlotInc`), which is onto. Every use of a whole incidence is a condition
`R.prod e (inc t) = e`, which holds at the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The incidence of the host of the cell**: one incidence, the unit. -/
def unitIncZ : Unit → R.Reg → L.K := fun _ => R.unit

/-- **The slot moves of the incidence**: the identity. -/
def unitSlotInc : R.Perms → Unit → Unit := fun _ d => d

variable {R} (laws : R.Laws)

include laws in
/-- The incidence is central. -/
theorem unitIncZ_central : ∀ d, R.IsCentral (R.unitIncZ d) := fun _ => R.isCentral_unit laws

include laws in
/-- The incidence is self-adjoint. -/
theorem unitIncZ_star : ∀ d, R.star (R.unitIncZ d) = R.unitIncZ d := fun _ => star_unit_eq laws

include laws in
/-- The incidence is idempotent. -/
theorem unitIncZ_idem : ∀ d, R.prod (R.unitIncZ d) (R.unitIncZ d) = R.unitIncZ d :=
  fun _ => R.prod_unit_left' laws R.unit

/-- The incidence acts equally on both sides of every letter. -/
theorem unitIncZ_letter : ∀ d c, ocut R (R.unitIncZ d) (oid laws [c]) = rcut laws (R.unitIncZ d) (oid laws [c]) :=
  fun _ c => unit_letter laws c

include laws in
/-- **Every slot permutation fixes the incidence**, so it is covariant for every group of slot permutations. -/
theorem slotAction_unitIncZ (H : Subgroup R.Perms) :
    ∀ g ∈ H, ∀ d, R.slotAction g *ᵥ R.unitIncZ d = R.unitIncZ (R.unitSlotInc g d) :=
  fun g _ _ => laws.slotAction_unit g

/-- The slot moves of the incidence are onto. -/
theorem unitSlotInc_surj (H : Subgroup R.Perms) : ∀ g ∈ H, ∀ d' : Unit, ∃ d, R.unitSlotInc g d = d' :=
  fun _ _ d' => ⟨d', rfl⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
