module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbitCentre
public import SymPlGH.Evaluation.Odd.Record.TransportUnbend

@[expose] public section

attribute [local simp] Function.swap

/-!
# The separability map formed with the projection beside the inputs

See Lemma 15.17.

For a product `m` and a self-crossing `c` supported on `E ⊗ E`, with `E` idempotent, the separability morphism is the
composite formed with `E` in place of the identities beside the inputs (`sepMorW_eq_cut`). For opened maps this is
the reading of `M (E ⊗ M X)(M^† U ⊗ E)` (`sepEO`, `wordRd_sepEO`), and the column `M (1 ⊗ S) M^†` is the reading of
`M (E ⊗ S) M^†` (`sepColEO`, `wordRd_sepColEO`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Symmetric (sepMorW)

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- A map absorbing `E ⊗ E` for idempotent `E` absorbs `E ▷ H`. -/
theorem whiskerRight_comp_of_cut {H : C} {E : H ⟶ H} {Z : C} {m : H ⊗ H ⟶ Z} (hE : E ≫ E = E)
    (hm : (E ⊗ₘ E) ≫ m = m) : (E ▷ H) ≫ m = m := by
  conv_lhs => rw [← hm]
  rw [← Category.assoc, ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, hE,
    Category.id_comp, hm]

/-- A map absorbing `E ⊗ E` for idempotent `E` absorbs `H ◁ E`. -/
theorem whiskerLeft_comp_of_cut {H : C} {E : H ⟶ H} {Z : C} {m : H ⊗ H ⟶ Z} (hE : E ≫ E = E)
    (hm : (E ⊗ₘ E) ≫ m = m) : (H ◁ E) ≫ m = m := by
  conv_lhs => rw [← hm]
  rw [← Category.assoc, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, hE,
    Category.id_comp, hm]

/-- **The separability morphism formed with the projection beside the inputs**: for `m` and `c` supported on
`E ⊗ E`, `λ⁻¹ ((η m^†) ⊗ E) α (E ⊗ c m) m` is the separability morphism. -/
theorem sepMorW_eq_cut (d : MonoidalDagger C) {H : C} {E : H ⟶ H} {m : H ⊗ H ⟶ H} (η : 𝟙_ C ⟶ H)
    {c : H ⊗ H ⟶ H ⊗ H} (hE : E ≫ E = E) (hm : (E ⊗ₘ E) ≫ m = m) (hc : (E ⊗ₘ E) ≫ c = c) :
    (λ_ H).inv ≫ ((η ≫ d.adjoint m) ⊗ₘ E) ≫ (α_ H H H).hom ≫ (E ⊗ₘ (c ≫ m)) ≫ m = sepMorW d m η c := by
  unfold sepMorW
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [whiskerRight_comp_of_cut hE hm, ← Category.assoc ((H ⊗ H) ◁ E),
    MonoidalCategory.associator_naturality_right, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← Category.assoc (H ◁ E), whiskerLeft_comp_of_cut hE hc]

/-- **The column formed with the projection beside the input.** -/
theorem column_eq_cut (d : MonoidalDagger C) {H : C} {E : H ⟶ H} {m : H ⊗ H ⟶ H} (S : H ⟶ H) (hE : E ≫ E = E)
    (hm : (E ⊗ₘ E) ≫ m = m) : d.adjoint m ≫ (E ⊗ₘ S) ≫ m = d.adjoint m ≫ (H ◁ S) ≫ m := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, whiskerRight_comp_of_cut hE hm]

end General

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {h : List (Fin R.letters)}

/-- **The separability map of opened maps formed with the projection beside the inputs**:
`M (E ⊗ M X) (M^† U ⊗ E)`. -/
def sepEO (M : R.OMap (h ++ h) h) (U : R.OMap [] h) (X : R.OMap (h ++ h) (h ++ h)) (E : R.OMap h h) : R.OMap h h :=
  ocomp laws M (ocomp laws (otensor laws E (ocomp laws M X))
    (ocast R (List.nil_append h) (List.append_assoc h h h) (otensor laws (ocomp laws (oadj laws M) U) E)))

/-- **The column of opened maps formed with the projection beside the input**: `M (E ⊗ S) M^†`. -/
def sepColEO (M : R.OMap (h ++ h) h) (S E : R.OMap h h) : R.OMap h h :=
  ocomp laws M (ocomp laws (otensor laws E S) (oadj laws M))

variable {laws} {M : R.OMap (h ++ h) h} {U : R.OMap [] h} {X : R.OMap (h ++ h) (h ++ h)} {E : R.OMap h h}

/-- The separability map built from bimodule maps is a bimodule map. -/
theorem obimod_sepEO (hM : R.OBimod laws M) (hU : R.OBimod laws U) (hX : R.OBimod laws X) (hE : R.OBimod laws E) :
    R.OBimod laws (sepEO laws M U X E) :=
  obimod_ocomp hM (obimod_ocomp (obimod_otensor hE (obimod_ocomp hM hX))
    (obimod_ocast _ _ (obimod_otensor (obimod_ocomp (obimod_oadj laws hM) hU) hE)))

/-- **The reading of the separability map formed with the projection beside the inputs is the separability
morphism of the readings**, when the product and the crossing are supported on `E ⊗ E`. -/
theorem wordRd_sepEO (hM : R.OBimod laws M) (hU : R.OBimod laws U) (hX : R.OBimod laws X) (hE : R.OBimod laws E)
    (hEE : wordRd laws E ≫ wordRd laws E = wordRd laws E)
    (hm : (wordRd laws E ⊗ₘ wordRd laws E) ≫ wordRd laws M = wordRd laws M)
    (hc : (wordRd laws E ⊗ₘ wordRd laws E) ≫ wordRd laws X = wordRd laws X) :
    wordRd laws (sepEO laws M U X E) =
      sepMorW (wordDagger laws) (wordRd laws M) (wordRd laws U) (wordRd laws X) := by
  have hA := obimod_ocomp (obimod_oadj laws hM) hU
  rw [← sepMorW_eq_cut (wordDagger laws) (wordRd laws U) hEE hm hc]
  unfold sepEO
  rw [wordRd_ocomp laws (obimod_ocomp (obimod_otensor hE (obimod_ocomp hM hX))
      (obimod_ocast _ _ (obimod_otensor hA hE))) hM,
    wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor hA hE)) (obimod_otensor hE (obimod_ocomp hM hX)),
    wordRd_ocast, wordRd_otensor laws hA hE, wordRd_otensor laws hE (obimod_ocomp hM hX),
    wordRd_ocomp laws hU (obimod_oadj laws hM), wordRd_oadj laws hM, wordRd_ocomp laws hX hM]
  simp only [Category.assoc]
  rfl

/-- **The reading of the column formed with the projection beside the input.** -/
theorem wordRd_sepColEO {S : R.OMap h h} (hM : R.OBimod laws M) (hS : R.OBimod laws S) (hE : R.OBimod laws E)
    (hEE : wordRd laws E ≫ wordRd laws E = wordRd laws E)
    (hm : (wordRd laws E ⊗ₘ wordRd laws E) ≫ wordRd laws M = wordRd laws M) :
    wordRd laws (sepColEO laws M S E) =
      (wordDagger laws).adjoint (wordRd laws M) ≫ ((⟨h⟩ : WordCat laws) ◁ wordRd laws S) ≫ wordRd laws M := by
  rw [← column_eq_cut (wordDagger laws) (wordRd laws S) hEE hm]
  unfold sepColEO
  rw [wordRd_ocomp laws (obimod_ocomp (obimod_otensor hE hS) (obimod_oadj laws hM)) hM,
    wordRd_ocomp laws (obimod_oadj laws hM) (obimod_otensor hE hS), wordRd_oadj laws hM, wordRd_otensor laws hE hS,
    Category.assoc]

variable (laws) in
/-- **Scales of the product and the unit come out of the separability map** as `a a ā b`. -/
theorem sepEO_smul (a b : L.K) (M : R.OMap (h ++ h) h) (U : R.OMap [] h) (X : R.OMap (h ++ h) (h ++ h))
    (E : R.OMap h h) : sepEO laws (a • M) (b • U) X E = (a * (a * (R.conj a * b))) • sepEO laws M U X E := by
  unfold sepEO
  rw [oadj_smul laws, ocomp_smul_left (laws := laws) (R.conj a), ocomp_smul_right (laws := laws) b,
    otensor_smul_left (laws := laws) (R.conj a), otensor_smul_left (laws := laws) b, ocast_smul, ocast_smul,
    ocomp_smul_left (laws := laws) a M X, otensor_smul_right (laws := laws) a, ocomp_smul_left (laws := laws) a M,
    ocomp_smul_right (laws := laws) (R.conj a), ocomp_smul_right (laws := laws) b,
    ocomp_smul_left (laws := laws) a (otensor laws E (ocomp laws M X)),
    ocomp_smul_right (laws := laws) (R.conj a), ocomp_smul_right (laws := laws) b,
    ocomp_smul_right (laws := laws) a, smul_smul, smul_smul, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  ring

variable (laws) in
/-- **Scales come out of the column** as `a c ā`. -/
theorem sepColEO_smul (a c : L.K) (M : R.OMap (h ++ h) h) (S E : R.OMap h h) :
    sepColEO laws (a • M) (c • S) E = (a * (c * R.conj a)) • sepColEO laws M S E := by
  unfold sepColEO
  rw [oadj_smul laws, otensor_smul_right (laws := laws) c, ocomp_smul_right (laws := laws) (R.conj a),
    ocomp_smul_left (laws := laws) c, ocomp_smul_left (laws := laws) a, ocomp_smul_right (laws := laws) (R.conj a),
    ocomp_smul_right (laws := laws) c, smul_smul, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  ring

/-- A composite after a map cast along both words is the cast of the composite with the target cast moved. -/
theorem ocomp_ocast_both {u u' v v' w : List (Fin R.letters)} (hu : u = u') (hv : v = v') (g : R.OMap v' w)
    (f : R.OMap u v) : ocomp laws g (ocast R hu hv f) = ocast R hu rfl (ocomp laws (ocast R hv.symm rfl g) f) := by
  subst hu hv
  rfl

variable (laws) in
/-- **The separability map formed with the projection, with the reassociation moved onto the crossing side.** -/
theorem sepEO_eq_cast (M : R.OMap (h ++ h) h) (U : R.OMap [] h) (X : R.OMap (h ++ h) (h ++ h)) (E : R.OMap h h) :
    sepEO laws M U X E = ocast R (List.nil_append h) rfl (ocomp laws M (ocomp laws
      (ocast R (List.append_assoc h h h).symm rfl (otensor laws E (ocomp laws M X)))
      (otensor laws (ocomp laws (oadj laws M) U) E))) := by
  unfold sepEO
  rw [ocomp_ocast_both (List.nil_append h) (List.append_assoc h h h), ocomp_ocast_src laws (List.nil_append h)]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
