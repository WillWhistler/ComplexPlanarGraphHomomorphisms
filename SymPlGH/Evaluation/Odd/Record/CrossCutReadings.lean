module

public import SymPlGH.Evaluation.Odd.Record.VacuumCutForms
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws
public import SymPlGH.Evaluation.Odd.Structure.RangePassageCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readings of a self-crossing of a host of opened maps from its laws cut by the projection (Lemma 15.16)

Lemmas 15.16 and 15.17.

For a host of opened maps (projection `e`, product, unit) of a record word and a bimodule self-crossing `X`, the
laws of `X` as opened maps cut by `e` (the associators read as the identifications of the juxtaposed words followed
by `e ⊗ e ⊗ e`) give the crossing laws of the readings written with whiskers, as `rangePassageOfReadings` takes them:
`wordRd_cross_supp`, `wordRd_cross_unitary`, `wordRd_cross_inv`, `wordRd_cross_mul`, `wordRd_cross_unit`,
`wordRd_cross_braid`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {w : List (Fin R.letters)}
  {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w} {X : R.OMap (w ++ w) (w ++ w)}

set_option hygiene false in
local notation "HW" => (⟨w⟩ : WordCat laws)

set_option hygiene false in
local notation "AHo" => ocast R (List.append_assoc w w w).symm rfl (otensor laws e (otensor laws e e))

set_option hygiene false in
local notation "AIo" => ocast R (List.append_assoc w w w) rfl (otensor laws (otensor laws e e) e)

variable {laws}

/-- The reading of the identification `w (w w) = (w w) w` followed by the projections. -/
theorem wordRd_assocProj (hE : R.OBimod laws e) :
    wordRd laws (AHo) = (α_ HW HW HW).hom ≫ (wordRd laws e ⊗ₘ (wordRd laws e ⊗ₘ wordRd laws e)) := by
  rw [wordRd_ocast, wordRd_otensor laws hE (obimod_otensor hE hE), wordRd_otensor laws hE hE, eqToHom_refl,
    Category.comp_id]
  rfl

/-- The reading of the identification `(w w) w = w (w w)` followed by the projections. -/
theorem wordRd_assocInvProj (hE : R.OBimod laws e) :
    wordRd laws (AIo) = (α_ HW HW HW).inv ≫ ((wordRd laws e ⊗ₘ wordRd laws e) ⊗ₘ wordRd laws e) := by
  rw [wordRd_ocast, wordRd_otensor laws (obimod_otensor hE hE) hE, wordRd_otensor laws hE hE, eqToHom_refl,
    Category.comp_id]
  rfl

/-- **The reading of a supported self-crossing is supported.** -/
theorem wordRd_cross_supp (hE : R.OBimod laws e) (hX : R.OBimod laws X)
    (h : ocomp laws (otensor laws e e) (ocomp laws X (otensor laws e e)) = X) :
    (wordRd laws e ⊗ₘ wordRd laws e) ≫ wordRd laws X ≫ (wordRd laws e ⊗ₘ wordRd laws e) = wordRd laws X := by
  have hEE := obimod_otensor hE hE
  have e1 := congrArg (wordRd laws) h
  rw [wordRd_ocomp laws (obimod_ocomp hX hEE) hEE, wordRd_ocomp laws hEE hX, wordRd_otensor laws hE hE] at e1
  simpa only [Category.assoc] using e1

/-- **The reading of a unitary self-crossing is unitary.** -/
theorem wordRd_cross_unitary (hE : R.OBimod laws e) (hX : R.OBimod laws X)
    (h : ocomp laws (oadj laws X) X = otensor laws e e) :
    wordRd laws X ≫ (wordDagger laws).adjoint (wordRd laws X) = wordRd laws e ⊗ₘ wordRd laws e := by
  rw [← wordRd_oadj laws hX, ← wordRd_ocomp laws hX (obimod_oadj laws hX), h, wordRd_otensor laws hE hE]

/-- **The reading of an involutive self-crossing is an involution.** -/
theorem wordRd_cross_inv (hE : R.OBimod laws e) (hX : R.OBimod laws X)
    (h : ocomp laws X X = otensor laws e e) :
    wordRd laws X ≫ wordRd laws X = wordRd laws e ⊗ₘ wordRd laws e := by
  rw [← wordRd_ocomp laws hX hX, h, wordRd_otensor laws hE hE]

/-- **The reading of a self-crossing natural for the product**, from the law cut by the projection. -/
theorem wordRd_cross_mul (hE : R.OBimod laws e) (hM : R.OBimod laws mul) (hX : R.OBimod laws X)
    (idem : ocomp laws e e = e) (h₂ : ocomp laws mul (otensor laws e e) = mul)
    (hs : ocomp laws (otensor laws e e) (ocomp laws X (otensor laws e e)) = X)
    (h : ocomp laws X (otensor laws mul e) = ocomp laws (otensor laws e mul) (ocomp laws (AHo)
      (ocomp laws (otensor laws X e) (ocomp laws (AIo) (ocomp laws (otensor laws e X) (AHo)))))) :
    (wordRd laws mul ▷ HW) ≫ wordRd laws X = (α_ HW HW HW).hom ≫ (HW ◁ wordRd laws X) ≫
      (α_ HW HW HW).inv ≫ (wordRd laws X ▷ HW) ≫ (α_ HW HW HW).hom ≫ (HW ◁ wordRd laws mul) := by
  have hi := wordRd_idem_of_omap laws hE idem
  have hXs := wordRd_cross_supp hE hX hs
  have hm := wordRd_tensor_mul_of_omap laws hE hM h₂
  have hAH := obimod_ocast (List.append_assoc w w w).symm rfl (obimod_otensor hE (obimod_otensor hE hE))
  have hAI := obimod_ocast (List.append_assoc w w w) rfl (obimod_otensor (obimod_otensor hE hE) hE)
  have hXE := obimod_otensor hX hE
  have hEX := obimod_otensor hE hX
  have p1 := obimod_ocomp hEX hAH
  have p2 := obimod_ocomp hAI p1
  have p3 := obimod_ocomp hXE p2
  have p4 := obimod_ocomp hAH p3
  have e1 := congrArg (wordRd laws) h
  rw [wordRd_ocomp laws (obimod_otensor hM hE) hX, wordRd_otensor laws hM hE,
    wordRd_ocomp laws p4 (obimod_otensor hE hM), wordRd_ocomp laws p3 hAH, wordRd_ocomp laws p2 hXE,
    wordRd_ocomp laws p1 hAI, wordRd_ocomp laws hAH hEX, wordRd_otensor laws hE hM, wordRd_otensor laws hX hE,
    wordRd_otensor laws hE hX, wordRd_assocProj hE, wordRd_assocInvProj hE] at e1
  rw [CrossCut.whiskerRight_comp hi hXs, e1, CrossCut.mul_rhs hi hXs hm]
  simp only [Category.assoc]

/-- **The reading of a self-crossing natural for the unit**, from the law cut by the projection. -/
theorem wordRd_cross_unit (hE : R.OBimod laws e) (hU : R.OBimod laws unit) (hX : R.OBimod laws X)
    (idem : ocomp laws e e = e) (hs : ocomp laws (otensor laws e e) (ocomp laws X (otensor laws e e)) = X)
    (h : ocomp laws X (otensor laws unit e) = ocomp laws (ocast R (List.append_nil w) rfl (otensor laws e unit)) e) :
    (wordRd laws unit ▷ HW) ≫ wordRd laws X =
      (λ_ HW).hom ≫ wordRd laws e ≫ (ρ_ HW).inv ≫ (HW ◁ wordRd laws unit) := by
  have hi := wordRd_idem_of_omap laws hE idem
  have hXs := wordRd_cross_supp hE hX hs
  have e1 := congrArg (wordRd laws) h
  rw [wordRd_ocomp laws (obimod_otensor hU hE) hX, wordRd_otensor laws hU hE,
    wordRd_ocomp laws hE (obimod_ocast (List.append_nil w) rfl (obimod_otensor hE hU)), wordRd_ocast_append_nil,
    wordRd_otensor laws hE hU] at e1
  rw [CrossCut.whiskerRight_comp hi hXs, CrossCut.unit_rhs hi]
  exact e1.trans (Category.id_comp _).symm

/-- **The reading of a braided self-crossing is braided**, from the relation cut by the projections. -/
theorem wordRd_cross_braid (hE : R.OBimod laws e) (hX : R.OBimod laws X) (idem : ocomp laws e e = e)
    (hs : ocomp laws (otensor laws e e) (ocomp laws X (otensor laws e e)) = X)
    (h : ocomp laws (AHo) (ocomp laws (otensor laws X e) (ocomp laws (AIo) (ocomp laws (otensor laws e X)
        (ocomp laws (AHo) (otensor laws X e))))) =
      ocomp laws (otensor laws e X) (ocomp laws (AHo) (ocomp laws (otensor laws X e) (ocomp laws (AIo)
        (ocomp laws (otensor laws e X) (AHo)))))) :
    (wordRd laws X ▷ HW) ≫ ((α_ HW HW HW).hom ≫ (HW ◁ wordRd laws X) ≫ (α_ HW HW HW).inv ≫
        (wordRd laws X ▷ HW) ≫ (α_ HW HW HW).hom) =
      ((α_ HW HW HW).hom ≫ (HW ◁ wordRd laws X) ≫ (α_ HW HW HW).inv ≫ (wordRd laws X ▷ HW) ≫
        (α_ HW HW HW).hom) ≫ (HW ◁ wordRd laws X) := by
  have hi := wordRd_idem_of_omap laws hE idem
  have hXs := wordRd_cross_supp hE hX hs
  have hAH := obimod_ocast (List.append_assoc w w w).symm rfl (obimod_otensor hE (obimod_otensor hE hE))
  have hAI := obimod_ocast (List.append_assoc w w w) rfl (obimod_otensor (obimod_otensor hE hE) hE)
  have hXE := obimod_otensor hX hE
  have hEX := obimod_otensor hE hX
  have l1 := obimod_ocomp hAH hXE
  have l2 := obimod_ocomp hEX l1
  have l3 := obimod_ocomp hAI l2
  have l4 := obimod_ocomp hXE l3
  have r1 := obimod_ocomp hEX hAH
  have r2 := obimod_ocomp hAI r1
  have r3 := obimod_ocomp hXE r2
  have r4 := obimod_ocomp hAH r3
  have e1 := congrArg (wordRd laws) h
  rw [wordRd_ocomp laws l4 hAH, wordRd_ocomp laws l3 hXE, wordRd_ocomp laws l2 hAI, wordRd_ocomp laws l1 hEX,
    wordRd_ocomp laws hXE hAH, wordRd_ocomp laws r4 hEX, wordRd_ocomp laws r3 hAH, wordRd_ocomp laws r2 hXE,
    wordRd_ocomp laws r1 hAI, wordRd_ocomp laws hAH hEX, wordRd_otensor laws hX hE, wordRd_otensor laws hE hX,
    wordRd_assocProj hE, wordRd_assocInvProj hE] at e1
  rw [CrossCut.braid_lhs hi hXs, CrossCut.braid_rhs hi hXs]
  simpa only [Category.assoc] using e1

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
