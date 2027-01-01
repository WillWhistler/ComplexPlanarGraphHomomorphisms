module

public import SymPlGH.Evaluation.Odd.Record.CrossCutReadings
public import SymPlGH.Evaluation.Odd.Record.FrameCoupons
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The readings, at a datum with other coupons, of the cut laws of a self-crossing

Section 15, Lemmas 15.16 and 15.17.

The datum `R.withCoupons n cin cout cp` has the opened maps of `R`, composed, tensored, adjoined and identified alike,
and the same bimodule maps. So the cut laws of a self-crossing written at `R` give the crossing laws of the readings
at the datum with other coupons (`wordRd_cross_supp_withCoupons`, …, `wordRd_cross_braid_withCoupons`). The bent datum
with the wire is the datum with the wire with other coupons.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) (n : ℕ)
  (cin cout : Fin n → List (Fin R.letters))
  (cp : ∀ k, Matrix (WordIdx R.letterDim (cout k)) (WordIdx R.letterDim (cin k)) L.K)
  {w : List (Fin R.letters)} {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
  {X : R.OMap (w ++ w) (w ++ w)}

open scoped Notation.lc

set_option hygiene false in
local notation "HW" => (⟨w⟩ : WordCat (lc))

set_option hygiene false in
local notation "AHa" => ocast R (List.append_assoc w w w).symm rfl (otensor laws e (otensor laws e e))

set_option hygiene false in
local notation "AIa" => ocast R (List.append_assoc w w w) rfl (otensor laws (otensor laws e e) e)

/-- The reading with other coupons of the support law of a self-crossing. -/
theorem wordRd_cross_supp_withCoupons (hE : R.OBimod laws e) (hX : R.OBimod laws X)
    (h : ocomp laws (otensor laws e e) (ocomp laws X (otensor laws e e)) = X) :
    (wordRd (lc) e ⊗ₘ wordRd (lc) e) ≫ wordRd (lc) X ≫ (wordRd (lc) e ⊗ₘ wordRd (lc) e) = wordRd (lc) X :=
  wordRd_cross_supp (laws := lc) hE hX h

/-- The reading with other coupons of the unitarity of a self-crossing. -/
theorem wordRd_cross_unitary_withCoupons (hE : R.OBimod laws e) (hX : R.OBimod laws X)
    (h : ocomp laws (oadj laws X) X = otensor laws e e) :
    wordRd (lc) X ≫ (wordDagger (lc)).adjoint (wordRd (lc) X) = wordRd (lc) e ⊗ₘ wordRd (lc) e :=
  wordRd_cross_unitary (laws := lc) hE hX h

/-- If a self-crossing `X` squares to `e ⊗ e`, its reading with other coupons squares to the tensor
    square of the reading of `e`. -/
theorem wordRd_cross_inv_withCoupons (hE : R.OBimod laws e) (hX : R.OBimod laws X)
    (h : ocomp laws X X = otensor laws e e) :
    wordRd (lc) X ≫ wordRd (lc) X = wordRd (lc) e ⊗ₘ wordRd (lc) e :=
  wordRd_cross_inv (laws := lc) hE hX h

set_option maxHeartbeats 1200000 in
/-- The reading with other coupons of the multiplication law of a self-crossing. -/
theorem wordRd_cross_mul_withCoupons (hE : R.OBimod laws e) (hM : R.OBimod laws mul) (hX : R.OBimod laws X)
    (idem : ocomp laws e e = e) (h₂ : ocomp laws mul (otensor laws e e) = mul)
    (hs : ocomp laws (otensor laws e e) (ocomp laws X (otensor laws e e)) = X)
    (h : ocomp laws X (otensor laws mul e) = ocomp laws (otensor laws e mul) (ocomp laws (AHa)
      (ocomp laws (otensor laws X e) (ocomp laws (AIa) (ocomp laws (otensor laws e X) (AHa)))))) :
    (wordRd (lc) mul ▷ HW) ≫ wordRd (lc) X = (α_ HW HW HW).hom ≫ (HW ◁ wordRd (lc) X) ≫
      (α_ HW HW HW).inv ≫ (wordRd (lc) X ▷ HW) ≫ (α_ HW HW HW).hom ≫ (HW ◁ wordRd (lc) mul) :=
  wordRd_cross_mul (laws := lc) hE hM hX idem h₂ hs h

/-- The reading with other coupons of the unit law of a self-crossing. -/
theorem wordRd_cross_unit_withCoupons (hE : R.OBimod laws e) (hU : R.OBimod laws unit) (hX : R.OBimod laws X)
    (idem : ocomp laws e e = e) (hs : ocomp laws (otensor laws e e) (ocomp laws X (otensor laws e e)) = X)
    (h : ocomp laws X (otensor laws unit e) = ocomp laws (ocast R (List.append_nil w) rfl (otensor laws e unit)) e) :
    (wordRd (lc) unit ▷ HW) ≫ wordRd (lc) X =
      (λ_ HW).hom ≫ wordRd (lc) e ≫ (ρ_ HW).inv ≫ (HW ◁ wordRd (lc) unit) :=
  wordRd_cross_unit (laws := lc) hE hU hX idem hs h

set_option maxHeartbeats 2120000 in
/-- The reading with other coupons of the braid law of a self-crossing. -/
theorem wordRd_cross_braid_withCoupons (hE : R.OBimod laws e) (hX : R.OBimod laws X) (idem : ocomp laws e e = e)
    (hs : ocomp laws (otensor laws e e) (ocomp laws X (otensor laws e e)) = X)
    (h : ocomp laws (AHa) (ocomp laws (otensor laws X e) (ocomp laws (AIa) (ocomp laws (otensor laws e X)
        (ocomp laws (AHa) (otensor laws X e))))) =
      ocomp laws (otensor laws e X) (ocomp laws (AHa) (ocomp laws (otensor laws X e) (ocomp laws (AIa)
        (ocomp laws (otensor laws e X) (AHa)))))) :
    (wordRd (lc) X ▷ HW) ≫ ((α_ HW HW HW).hom ≫ (HW ◁ wordRd (lc) X) ≫ (α_ HW HW HW).inv ≫
        (wordRd (lc) X ▷ HW) ≫ (α_ HW HW HW).hom) =
      ((α_ HW HW HW).hom ≫ (HW ◁ wordRd (lc) X) ≫ (α_ HW HW HW).inv ≫ (wordRd (lc) X ▷ HW) ≫
        (α_ HW HW HW).hom) ≫ (HW ◁ wordRd (lc) X) :=
  wordRd_cross_braid (laws := lc) hE hX idem hs h

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
