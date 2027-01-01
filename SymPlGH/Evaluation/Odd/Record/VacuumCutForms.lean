module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacuaSplit
public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusCut
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum

/-!
# The readings of the laws of a host of opened maps

Lemma 15.17 (a code realized in the opened word of its letters is special dagger Frobenius on the
range of its projection), Lemma 15.16.

For opened maps of a record word, bimodule, the forms of the associativity, the unit laws and the Frobenius law cut by
the projection (`RangeFrobenius.mul_assoc_of_cut` and its companions turn them into the laws of `SuppVacLaws`) are the
readings of the corresponding equations of opened maps along the identifications of the juxtaposed words
(`wordRd_mul_assoc_of_omap`, `wordRd_unit_mul_of_omap`, `wordRd_mul_unit_of_omap`, `wordRd_frobenius_of_omap`),
and the projection and support laws are read directly
(`wordRd_idem_of_omap`, `wordRd_adj_of_omap`, `wordRd_mul_supp_of_omap`, `wordRd_unit_supp_of_omap`,
`wordRd_special_of_omap`). The laws of a host of opened maps (`OpenedHostLaws`) are carried by the slot twists
(`OpenedHostLaws.twist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ### The readings of the laws of opened maps of a record word -/

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {h : List (Fin R.letters)}
  {E : R.OMap h h} {M : R.OMap (h ++ h) h} {U : R.OMap [] h}

/-- The reading of an idempotent opened map is idempotent. -/
theorem wordRd_idem_of_omap (hE : R.OBimod laws E) (idem : ocomp laws E E = E) :
    wordRd laws E ≫ wordRd laws E = wordRd laws E :=
  (wordRd_ocomp laws hE hE).symm.trans (congrArg (wordRd laws) idem)

/-- The reading of a self-adjoint opened map is self-adjoint. -/
theorem wordRd_adj_of_omap (hE : R.OBimod laws E) (adj : oadj laws E = E) :
    (wordDagger laws).adjoint (wordRd laws E) = wordRd laws E :=
  (wordRd_oadj laws hE).symm.trans (congrArg (wordRd laws) adj)

/-- The reading of a product supported on the projection. -/
theorem wordRd_mul_supp_of_omap (hE : R.OBimod laws E) (hM : R.OBimod laws M) (h₁ : ocomp laws E M = M)
    (h₂ : ocomp laws M (otensor laws E E) = M) :
    (wordRd laws E ⊗ₘ wordRd laws E) ≫ wordRd laws M ≫ wordRd laws E = wordRd laws M := by
  rw [← wordRd_ocomp laws hM hE, h₁, ← wordRd_otensor laws hE hE, ← wordRd_ocomp laws (obimod_otensor hE hE) hM, h₂]

/-- The reading of a product supported on `E ⊗ E`. -/
theorem wordRd_tensor_mul_of_omap (hE : R.OBimod laws E) (hM : R.OBimod laws M)
    (h₂ : ocomp laws M (otensor laws E E) = M) : (wordRd laws E ⊗ₘ wordRd laws E) ≫ wordRd laws M = wordRd laws M := by
  rw [← wordRd_otensor laws hE hE, ← wordRd_ocomp laws (obimod_otensor hE hE) hM, h₂]

/-- The reading of a unit in the range of the projection. -/
theorem wordRd_unit_supp_of_omap (hE : R.OBimod laws E) (hU : R.OBimod laws U) (h₁ : ocomp laws E U = U) :
    wordRd laws U ≫ wordRd laws E = wordRd laws U := by
  rw [← wordRd_ocomp laws hU hE, h₁]

/-- The reading of a special product. -/
theorem wordRd_special_of_omap (hM : R.OBimod laws M)
    (h₁ : ocomp laws M (oadj laws M) = E) :
    (wordDagger laws).adjoint (wordRd laws M) ≫ wordRd laws M = wordRd laws E := by
  rw [← wordRd_oadj laws hM, ← wordRd_ocomp laws (obimod_oadj laws hM) hM, h₁]

/-- **The reading of an associative product** along the reassociation of the juxtaposed words. -/
theorem wordRd_mul_assoc_of_omap (hE : R.OBimod laws E) (hM : R.OBimod laws M) (idem : ocomp laws E E = E)
    (h₂ : ocomp laws M (otensor laws E E) = M)
    (hl : ocomp laws M (otensor laws M E) =
      ocast R (List.append_assoc h h h).symm rfl (ocomp laws M (otensor laws E M))) :
    (wordRd laws M ▷ (⟨h⟩ : WordCat laws)) ≫ wordRd laws M =
      (α_ (⟨h⟩ : WordCat laws) ⟨h⟩ ⟨h⟩).hom ≫ ((⟨h⟩ : WordCat laws) ◁ wordRd laws M) ≫ wordRd laws M := by
  refine Structure.RangeFrobenius.mul_assoc_of_cut (wordRd_idem_of_omap laws hE idem)
    (wordRd_tensor_mul_of_omap laws hE hM h₂) ?_
  have e := congrArg (wordRd laws) hl
  rw [wordRd_ocomp laws (obimod_otensor hM hE) hM, wordRd_otensor laws hM hE, wordRd_ocast,
    wordRd_ocomp laws (obimod_otensor hE hM) hM, wordRd_otensor laws hE hM, eqToHom_refl, Category.comp_id] at e
  exact e

/-- **The reading of a left unit**, on the range of the projection. -/
theorem wordRd_unit_mul_of_omap (hE : R.OBimod laws E) (hM : R.OBimod laws M) (hU : R.OBimod laws U)
    (idem : ocomp laws E E = E) (h₂ : ocomp laws M (otensor laws E E) = M) (hl : ocomp laws M (otensor laws U E) = E) :
    (λ_ (⟨h⟩ : WordCat laws)).inv ≫ (wordRd laws U ▷ (⟨h⟩ : WordCat laws)) ≫ wordRd laws M = wordRd laws E := by
  refine Structure.RangeFrobenius.unit_mul_of_cut (wordRd_idem_of_omap laws hE idem)
    (wordRd_tensor_mul_of_omap laws hE hM h₂) ?_
  have e := congrArg (wordRd laws) hl
  rw [wordRd_ocomp laws (obimod_otensor hU hE) hM, wordRd_otensor laws hU hE] at e
  exact (leftUnitor_inv_comp_word laws h _).trans e

/-- **The reading of a right unit**, on the range of the projection, along the identification of the word juxtaposed
with the empty word. -/
theorem wordRd_mul_unit_of_omap (hE : R.OBimod laws E) (hM : R.OBimod laws M) (hU : R.OBimod laws U)
    (idem : ocomp laws E E = E) (h₂ : ocomp laws M (otensor laws E E) = M)
    (hl : ocomp laws M (otensor laws E U) = ocast R (List.append_nil h).symm rfl E) :
    (ρ_ (⟨h⟩ : WordCat laws)).inv ≫ ((⟨h⟩ : WordCat laws) ◁ wordRd laws U) ≫ wordRd laws M = wordRd laws E := by
  refine Structure.RangeFrobenius.mul_unit_of_cut (wordRd_idem_of_omap laws hE idem)
    (wordRd_tensor_mul_of_omap laws hE hM h₂) ?_
  have e := congrArg (wordRd laws) hl
  rw [wordRd_ocomp laws (obimod_otensor hE hU) hM, wordRd_otensor laws hE hU, wordRd_ocast, eqToHom_refl,
    Category.comp_id] at e
  rw [e, ← Category.assoc,
    ← eqToHom_word_nil_right laws h (congrArg (WordCat.mk (laws := laws)) (List.append_nil h).symm),
    eqToHom_trans, eqToHom_refl, Category.id_comp]

/-- **The reading of the Frobenius law** along the reassociation of the juxtaposed words. -/
theorem wordRd_frobenius_of_omap (hE : R.OBimod laws E) (hM : R.OBimod laws M) (idem : ocomp laws E E = E)
    (adj : oadj laws E = E) (h₂ : ocomp laws M (otensor laws E E) = M)
    (hl : ocomp laws (otensor laws M E) (ocast R rfl (List.append_assoc h h h).symm (otensor laws E (oadj laws M))) =
      ocomp laws (oadj laws M) M) :
    ((⟨h⟩ : WordCat laws) ◁ (wordDagger laws).adjoint (wordRd laws M)) ≫ (α_ (⟨h⟩ : WordCat laws) ⟨h⟩ ⟨h⟩).inv ≫
        (wordRd laws M ▷ (⟨h⟩ : WordCat laws)) =
      wordRd laws M ≫ (wordDagger laws).adjoint (wordRd laws M) := by
  refine Structure.RangeFrobenius.frobenius_of_cut (D := wordDagger laws) (wordRd_idem_of_omap laws hE idem)
    (wordRd_tensor_mul_of_omap laws hE hM h₂) (wordRd_adj_of_omap laws hE adj) ?_
  have hA := obimod_otensor hE (obimod_oadj laws hM)
  have e := congrArg (wordRd laws) hl
  rw [wordRd_ocomp laws (obimod_ocast _ _ hA) (obimod_otensor hM hE), wordRd_ocast, wordRd_otensor laws hE
      (obimod_oadj laws hM), wordRd_oadj laws hM, wordRd_otensor laws hM hE, eqToHom_refl, Category.id_comp,
    wordRd_ocomp laws hM (obimod_oadj laws hM), wordRd_oadj laws hM] at e
  rw [← e, Category.assoc]
  rfl


/-! ### The laws of a host of opened maps and their slot twists -/

variable (E M U) in
/-- **The laws of a host of opened maps of a record word** (Lemmas 15.16 and 15.17): bimodule projection, product
and unit; the projection idempotent and self-adjoint; the product and the unit in its range and the product supported
on `E ⊗ E`; associativity, the unit laws, the special and the Frobenius law, along the identifications of the
juxtaposed words. -/
structure OpenedHostLaws : Prop where
  obimod_e : R.OBimod laws E
  obimod_mul : R.OBimod laws M
  obimod_unit : R.OBimod laws U
  e_idem : ocomp laws E E = E
  e_adj : oadj laws E = E
  e_mul : ocomp laws E M = M
  mul_ee : ocomp laws M (otensor laws E E) = M
  e_unit : ocomp laws E U = U
  mul_assoc : ocomp laws M (otensor laws M E) =
    ocast R (List.append_assoc h h h).symm rfl (ocomp laws M (otensor laws E M))
  unit_mul : ocomp laws M (otensor laws U E) = E
  mul_unit : ocomp laws M (otensor laws E U) = ocast R (List.append_nil h).symm rfl E
  special : ocomp laws M (oadj laws M) = E
  frobenius : ocomp laws (otensor laws M E)
      (ocast R rfl (List.append_assoc h h h).symm (otensor laws E (oadj laws M))) = ocomp laws (oadj laws M) M

namespace OpenedHostLaws

variable {laws}

/-- **The slot twist of a host satisfies the laws of the host** (Lemma 13.27): the twist is compatible with the
composites, the tensor products, the adjoints and the identifications of words. -/
theorem twist (hL : OpenedHostLaws laws E M U) (g : R.Perms) :
    OpenedHostLaws laws (otwist laws g E) (otwist laws g M) (otwist laws g U) where
  obimod_e := obimod_otwist laws g hL.obimod_e
  obimod_mul := obimod_otwist laws g hL.obimod_mul
  obimod_unit := obimod_otwist laws g hL.obimod_unit
  e_idem := by rw [← otwist_ocomp laws g hL.obimod_e.1, hL.e_idem]
  e_adj := by rw [← otwist_oadj, hL.e_adj]
  e_mul := by rw [← otwist_ocomp laws g hL.obimod_e.1, hL.e_mul]
  mul_ee := by rw [← otwist_otensor, ← otwist_ocomp laws g hL.obimod_mul.1, hL.mul_ee]
  e_unit := by rw [← otwist_ocomp laws g hL.obimod_e.1, hL.e_unit]
  mul_assoc := by
    rw [← otwist_otensor, ← otwist_ocomp laws g hL.obimod_mul.1, hL.mul_assoc, otwist_ocast,
      otwist_ocomp laws g hL.obimod_mul.1, otwist_otensor]
  unit_mul := by rw [← otwist_otensor, ← otwist_ocomp laws g hL.obimod_mul.1, hL.unit_mul]
  mul_unit := by rw [← otwist_otensor, ← otwist_ocomp laws g hL.obimod_mul.1, hL.mul_unit, otwist_ocast]
  special := by rw [← otwist_oadj, ← otwist_ocomp laws g hL.obimod_mul.1, hL.special]
  frobenius := by
    rw [← otwist_oadj, ← otwist_otensor laws g E (oadj laws M), ← otwist_ocast, ← otwist_otensor laws g M E,
      ← otwist_ocomp laws g (obimod_otensor hL.obimod_mul hL.obimod_e).1, hL.frobenius,
      otwist_ocomp laws g (obimod_oadj laws hL.obimod_mul).1, otwist_oadj]

end OpenedHostLaws

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
