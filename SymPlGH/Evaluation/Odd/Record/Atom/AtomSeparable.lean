module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomSetup
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeCross

@[expose] public section

attribute [local simp] Function.swap

/-!
# The separability map and the loop of a whole letter at an atom

Lemma 15.21 (the separability tensor of a letter algebra), Lemma 15.17
(`H_Y` is graded-simple), Lemma 15.24 (the loop `w^† s w` of a letter, `w = m^† u`).

* `WholeLifts.sepMor_eq_proj`: the separability map of a whole type with the range projections in place of the
  identities, the product and the crossing merged.
* `AtomDatum.sepMap_eq`, `AtomDatum.loopMap_eq`: cut by the atom, the separability map and the loop are composites of
  the cup `m^† u`, the crossing and the product at the atom.
* `AtomWord.sepW_eq`: in the neutral category at the atom the separability composite of a letter algebra (the cup on
  the left, the symmetry of its second leg with the input, then two products, `AtomWord.sepW`) is `u^† ≫ u`, by the
  separability law of the whole lifts; `AtomWord.loopW_eq`: the cup closed through the symmetry is the loop.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open SymPlGH.Evaluation.Symmetric (frobeniusCup)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws}

/-- **The separability map with the range projections**: `m (π ⊗ m s) (w ⊗ π)`, `w = m^† u`, `s` the self-crossing. -/
theorem sepMor_eq_proj (hW : W.Laws) (t : W.T) :
    W.sepMor t = ocomp laws (W.mul t) (ocomp laws (otensor laws (W.proj t) (ocomp laws (W.mul t) (W.cross t t)))
      (ocast R (List.nil_append _) (List.append_assoc _ _ _)
        (otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) (W.proj t)))) := by
  have hm := hW.obimod_mul t
  have hπ := hW.obimod_proj t
  have hY : R.OBimod laws (ocomp laws (W.mul t) (W.cross t t)) := obimod_ocomp hm (hW.obimod_cross t t)
  have hcup : R.OBimod laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) :=
    obimod_ocomp (obimod_oadj laws hm) (hW.obimod_unit t)
  have e1 : ∀ {u : List (Fin R.letters)} (X : R.OMap u (W.word t ++ (W.word t ++ W.word t))),
      ocomp laws (otensor laws (oid laws (W.word t)) (W.mul t))
          (ocomp laws (otensor laws (oid laws (W.word t)) (W.cross t t)) X) =
        ocomp laws (otensor laws (oid laws (W.word t)) (ocomp laws (W.mul t) (W.cross t t))) X := by
    intro u X
    rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hm, ocomp_oid_right]
  have e2 : ocomp laws (W.mul t) (otensor laws (oid laws (W.word t)) (ocomp laws (W.mul t) (W.cross t t))) =
      ocomp laws (W.mul t) (otensor laws (W.proj t) (ocomp laws (W.mul t) (W.cross t t))) := by
    calc _ = ocomp laws (ocomp laws (W.mul t) (otensor laws (W.proj t) (W.proj t)))
          (otensor laws (oid laws (W.word t)) (ocomp laws (W.mul t) (W.cross t t))) := by rw [hW.mul_proj t]
      _ = _ := by
        rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hπ, ocomp_oid_right,
          ocomp_assoc laws (W.proj t) (W.mul t), hW.proj_mul]
  have hYπ : ocomp laws (ocomp laws (W.mul t) (W.cross t t)) (otensor laws (oid laws (W.word t)) (W.proj t)) =
      ocomp laws (W.mul t) (W.cross t t) := by
    rw [← ocomp_assoc, cross_proj_right hW]
  have e3 : ocomp laws (otensor laws (W.proj t) (ocomp laws (W.mul t) (W.cross t t)))
        (ocast R (List.nil_append _) (List.append_assoc _ _ _)
          (otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) (oid laws (W.word t)))) =
      ocomp laws (otensor laws (W.proj t) (ocomp laws (W.mul t) (W.cross t t)))
        (ocast R (List.nil_append _) (List.append_assoc _ _ _)
          (otensor laws (ocomp laws (oadj laws (W.mul t)) (W.unit t)) (W.proj t))) := by
    have hsplit : otensor laws (W.proj t) (ocomp laws (W.mul t) (W.cross t t)) =
        ocomp laws (otensor laws (W.proj t) (ocomp laws (W.mul t) (W.cross t t)))
          (otensor laws (oid laws (W.word t)) (otensor laws (oid laws (W.word t)) (W.proj t))) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hY, ocomp_oid_right, hYπ]
    conv_lhs => rw [hsplit, ← ocomp_assoc]
    congr 1
    apply eq_of_heq
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    refine (heq_ocomp (List.nil_append _).symm (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
      (heq_otensor_assoc _ _ _).symm (heq_ocast _ _ _)).trans ?_
    rw [otensor_oid_oid, otensor_ocomp_obimod laws _ _ _ _ hcup hπ, ocomp_oid_left laws _ hcup.1, ocomp_oid_right]
  rw [sepMor, e1, ocomp_assoc, e2, ← ocomp_assoc, e3]

end RecordDatum.WholeLifts

namespace AtomDatum

variable {D : AtomDatum laws}

/-- The uncut crossing of two pieces. -/
abbrev sym₀ (a c : Fin D.p) : R.OMap (D.wd [a, c]) (D.wd [c, a]) :=
  ocast R (D.W.wword_map_pair D.ty a c).symm (D.W.wword_map_pair D.ty c a).symm (D.W.cross (D.ty a) (D.ty c))

/-- The symmetry map of two letters is the cut of their symmetry by the atom. -/
theorem symMap_eq (a c : Fin D.p) : D.symMap a c = ocut R D.ev (sym₀ (D := D) a c) := rfl

/-- The symmetry of two letters is a bimodule map. -/
theorem obimod_sym₀ (a c : Fin D.p) : R.OBimod laws (sym₀ (D := D) a c) :=
  obimod_ocast _ _ (D.hW.obimod_cross _ _)

/-- The symmetry of two letters is the symmetry of their types. -/
theorem heq_sym₀ (a c : Fin D.p) : HEq (sym₀ (D := D) a c) (D.W.cross (D.ty a) (D.ty c)) := heq_ocast _ _ _

/-- The uncut cup `m^† u` of a piece. -/
abbrev cup₀ (a : Fin D.p) : R.OMap (D.wd []) (D.wd [a, a]) := ocomp laws (oadj laws (mul₀ (D := D) a)) (unit₀ a)

/-- The cup of a letter is a bimodule map. -/
theorem obimod_cup₀ (a : Fin D.p) : R.OBimod laws (cup₀ (D := D) a) :=
  obimod_ocomp (obimod_oadj laws (obimod_mul₀ a)) (obimod_unit₀ a)

/-- The cup of a letter is the cup of its type. -/
theorem heq_cup₀ (a : Fin D.p) :
    HEq (cup₀ (D := D) a) (ocomp laws (oadj laws (D.W.mul (D.ty a))) (D.W.unit (D.ty a))) :=
  heq_ocomp wd_nil (wd_one a) (wd_two a a) (heq_oadj (wd_two a a) (wd_one a) (heq_mul₀ a)) (heq_unit₀ a)

variable (D) in
/-- **The cup of the whole letter of a piece at the atom**: `m^† u`. -/
def cupMap (a : Fin D.p) : R.OMap (D.wd []) (D.wd [a, a]) := ocomp laws (oadj laws (D.mulMap a)) (D.unitMap a)

/-- The cup map of a letter is the cut of its cup by the atom. -/
theorem cupMap_eq (a : Fin D.p) : D.cupMap a = ocut R D.ev (cup₀ (D := D) a) := by
  rw [cupMap, oadj_mulMap, unitMap_eq, ocomp_cut_cut D _ _ (obimod_oadj laws (obimod_mul₀ a))]

/-- The cup map of a letter lies in the neutral category at the atom. -/
theorem at_cupMap (a : Fin D.p) : D.At (D.cupMap a) := at_ocomp (at_unitMap a) (at_oadj (at_mulMap a))

variable (D) in
/-- **The separability map of the whole letter of a piece at the atom.** -/
def sepMap (a : Fin D.p) : R.OMap (D.wd [a]) (D.wd [a]) :=
  ocut R D.ev (ocast R (wd_one a).symm (wd_one a).symm (D.W.sepMor (D.ty a)))

variable (D) in
/-- **The loop of the whole letter of a piece at the atom** (for Lemma 15.16). -/
def loopMap (a : Fin D.p) : R.OMap (D.wd []) (D.wd []) := ocut R D.ev (D.W.loop (D.ty a))

/-- **The separability map at the atom** is the cup on the left, the crossing of its second leg with the input, then
the two products. -/
theorem sepMap_eq (a : Fin D.p) :
    D.sepMap a = ocomp laws (D.mulMap a) (ocomp laws
      (tens (U := [a]) (V := [a]) (U' := [a, a]) (V' := [a]) (D.idm [a]) (ocomp laws (D.mulMap a) (D.symMap a a)))
      (tens (U := []) (V := [a, a]) (U' := [a]) (V' := [a]) (D.cupMap a) (D.idm [a]))) := by
  have hL : tens (U := [a]) (V := [a]) (U' := [a, a]) (V' := [a]) (D.idm [a])
      (ocomp laws (D.mulMap a) (D.symMap a a)) =
        ocut R D.ev (tens (πw (D := D) [a]) (ocomp laws (mul₀ (D := D) a) (sym₀ a a))) := by
    rw [mulMap_eq, symMap_eq, ocomp_cut_cut D _ _ (obimod_mul₀ a), idm_eq, tens_ocut_left,
      tens_ocut_right (obimod_projWord D.hW _) (projWord_idem D.hW _) _
        (obimod_ocomp (obimod_mul₀ a) (obimod_sym₀ a a)).1, ocut_ocut laws, D.e_idem]
  have hR : tens (U := []) (V := [a, a]) (U' := [a]) (V' := [a]) (D.cupMap a) (D.idm [a]) =
      ocut R D.ev (tens (cup₀ (D := D) a) (πw (D := D) [a])) := by
    rw [cupMap_eq, idm_eq, tens_ocut_left, tens_ocut_right (obimod_cup₀ a) (ocomp_oid_right laws _) _
      (leftLinear_projWord D.hW _), ocut_ocut laws, D.e_idem]
  rw [hL, hR, ocomp_cut_cut D (tens (U := [a]) (V := [a]) (U' := [a, a]) (V' := [a]) (πw (D := D) [a])
      (ocomp laws (mul₀ (D := D) a) (sym₀ a a))) _ (obimod_ocast _ _ (obimod_otensor (obimod_projWord D.hW _)
      (obimod_ocomp (obimod_mul₀ a) (obimod_sym₀ a a)))), mulMap_eq, ocomp_cut_cut D _ _ (obimod_mul₀ a), sepMap,
    sepMor_eq_proj D.hW]
  congr 1
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans (heq_ocomp (wd_one a).symm (wd_two a a).symm (wd_one a).symm (heq_mul₀ a).symm
    (heq_ocomp (wd_one a).symm (wd_three' a).symm (wd_two a a).symm ?_ ?_))
  · exact ((heq_tens _ _).trans (heq_otensor (wd_one a) (wd_one a) (wd_two a a) (wd_one a) (heq_π₁ a)
      (heq_ocomp (wd_two a a) (wd_two a a) (wd_one a) (heq_mul₀ a) (heq_sym₀ a a)))).symm
  · exact (heq_ocast _ _ _).trans ((heq_otensor wd_nil.symm (wd_two a a).symm (wd_one a).symm (wd_one a).symm
      (heq_cup₀ a).symm (heq_π₁ a).symm).trans (heq_tens _ _).symm)

/-- **The loop at the atom** is the cup closed through the crossing: `w^† s w`. -/
theorem loopMap_eq (a : Fin D.p) :
    D.loopMap a = ocomp laws (oadj laws (D.cupMap a)) (ocomp laws (D.symMap a a) (D.cupMap a)) := by
  rw [cupMap_eq, symMap_eq, ocomp_cut_cut D _ _ (obimod_sym₀ a a),
    oadj_ocut laws D.e_central _ (obimod_cup₀ a).2.1, D.e_star,
    ocomp_cut_cut D _ _ (obimod_oadj laws (obimod_cup₀ a)), loopMap]
  congr 1
  apply eq_of_heq
  exact (heq_ocomp wd_nil (wd_two a a) wd_nil (heq_oadj wd_nil (wd_two a a) (heq_cup₀ a))
    (heq_ocomp wd_nil (wd_two a a) (wd_two a a) (heq_sym₀ a a) (heq_cup₀ a))).symm

/-- The separability map of a letter lies in the neutral category at the atom. -/
theorem at_sepMap (a : Fin D.p) : D.At (D.sepMap a) := by
  rw [sepMap_eq]
  exact at_ocomp (at_ocomp (at_tens (at_cupMap a) (D.at_idm [a]))
    (at_tens (D.at_idm [a]) (at_ocomp (AtomWord.at_symMap a a) (at_mulMap a)))) (at_mulMap a)

/-- The loop map of a letter lies in the neutral category at the atom. -/
theorem at_loopMap (a : Fin D.p) : D.At (D.loopMap a) := by
  rw [loopMap_eq]
  exact at_ocomp (at_ocomp (at_cupMap a) (AtomWord.at_symMap a a)) (at_oadj (at_cupMap a))

/-- **The separability law at the atom** (Lemma 15.21): the separability map is `u u^†`. -/
theorem sepMap_eq_unit (a : Fin D.p) : D.sepMap a = ocomp laws (D.unitMap a) (oadj laws (D.unitMap a)) := by
  rw [oadj_unitMap, unitMap_eq, ocomp_cut_cut D _ _ (obimod_unit₀ a), sepMap, D.hW.separable]
  congr 1
  apply eq_of_heq
  exact (heq_ocast _ _ _).trans (heq_ocomp (wd_one a).symm wd_nil.symm (wd_one a).symm (heq_unit₀ a).symm
    (heq_oadj wd_nil.symm (wd_one a).symm (heq_unit₀ a).symm))

end AtomDatum

namespace AtomWord

open AtomDatum

variable {D : AtomDatum laws}

/-- The coevaluation of a letter in the category of atom words is the cup map of the letter. -/
theorem coev_eq (a : Fin D.p) : coev (D := D) a = ofAt (D.cupMap a) (at_cupMap a) := by
  rw [coev, frobeniusCup, adjoint_mul, unit]
  exact (ofAt_comp (at_unitMap a) (at_oadj (at_mulMap a))).symm

/-- **The separability composite of a letter algebra**: the cup on the left, the symmetry of its second leg with the
input, then the two products. -/
def sepW (a : Fin D.p) : letter (D := D) a ⟶ letter a :=
  (coev a ⊗ₘ 𝟙 (letter a) : (⟨[] ++ [a]⟩ : AtomWord laws D) ⟶ ⟨[a, a] ++ [a]⟩) ≫
    (𝟙 (letter a) ⊗ₘ (sym a a ≫ mul a) : (⟨[a] ++ [a, a]⟩ : AtomWord laws D) ⟶ ⟨[a] ++ [a]⟩) ≫ mul a

/-- The separability map of a letter in the category of atom words is the map attached to its separability map. -/
theorem sepW_eq_ofAt (a : Fin D.p) : sepW (D := D) a = ofAt (D.sepMap a) (at_sepMap a) := by
  have h1 : (coev a ⊗ₘ 𝟙 (letter a) : (⟨[] ++ [a]⟩ : AtomWord laws D) ⟶ ⟨[a, a] ++ [a]⟩) =
      ofAt (tens (U := []) (V := [a, a]) (U' := [a]) (V' := [a]) (D.cupMap a) (D.idm [a]))
        (at_tens (at_cupMap a) (D.at_idm [a])) := by
    rw [coev_eq, ← ofAt_idm [a]]
    exact tensorHom_ofAt (at_cupMap a) (D.at_idm [a])
  have h2 : (𝟙 (letter a) ⊗ₘ (sym a a ≫ mul a) : (⟨[a] ++ [a, a]⟩ : AtomWord laws D) ⟶ ⟨[a] ++ [a]⟩) =
      ofAt (tens (U := [a]) (V := [a]) (U' := [a, a]) (V' := [a]) (D.idm [a]) (ocomp laws (D.mulMap a) (D.symMap a a)))
        (at_tens (D.at_idm [a]) (at_ocomp (at_symMap a a) (at_mulMap a))) := by
    rw [sym, mul, ← ofAt_comp (at_symMap a a) (at_mulMap a), ← ofAt_idm [a]]
    exact tensorHom_ofAt (D.at_idm [a]) (at_ocomp (at_symMap a a) (at_mulMap a))
  have hc1 := ofAt_comp (D := D) (U := [] ++ [a]) (V := [a, a] ++ [a]) (X := [a] ++ [a])
    (at_tens (U := []) (V := [a, a]) (U' := [a]) (V' := [a]) (at_cupMap a) (D.at_idm [a]))
    (at_tens (U := [a]) (V := [a]) (U' := [a, a]) (V' := [a]) (D.at_idm [a])
      (at_ocomp (at_symMap a a) (at_mulMap a)))
  have hc2 := ofAt_comp (D := D) (U := [] ++ [a]) (V := [a] ++ [a]) (X := [a])
    (at_ocomp (at_tens (U := []) (V := [a, a]) (U' := [a]) (V' := [a]) (at_cupMap a) (D.at_idm [a]))
      (at_tens (U := [a]) (V := [a]) (U' := [a, a]) (V' := [a]) (D.at_idm [a])
        (at_ocomp (at_symMap a a) (at_mulMap a)))) (at_mulMap a)
  rw [sepW, h1, h2, mul]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ofAt (D.mulMap a) (at_mulMap a)) hc1.symm).trans
    (hc2.symm.trans (ofAt_congr (sepMap_eq a).symm _ _)))

/-- **The separability law of a letter algebra** (Lemmas 15.21 and 15.17): its separability composite is `u^† ≫ u`. -/
theorem sepW_eq (a : Fin D.p) : sepW (D := D) a = monoidalDagger.adjoint (unit a) ≫ unit a := by
  rw [sepW_eq_ofAt, adjoint_unit, unit]
  exact (ofAt_congr (sepMap_eq_unit a) _ _).trans (ofAt_comp (at_oadj (at_unitMap a)) (at_unitMap a))

/-- **The loop of a letter algebra**: its cup closed through the symmetry. -/
def loopW (a : Fin D.p) : 𝟙_ (AtomWord laws D) ⟶ 𝟙_ (AtomWord laws D) := coev a ≫ sym a a ≫ ev a

/-- The loop of a letter in the category of atom words is the loop map of the letter. -/
theorem loopW_eq (a : Fin D.p) : loopW (D := D) a = ofAt (D.loopMap a) (at_loopMap a) := by
  have hev : ev (D := D) a = ofAt (oadj laws (D.cupMap a)) (at_oadj (at_cupMap a)) := by
    rw [ev, coev_eq]
    exact adjoint_ofAt (at_cupMap a)
  have hc1 := ofAt_comp (D := D) (U := []) (V := [a, a]) (X := [a, a]) (at_cupMap a) (at_symMap a a)
  have hc2 := ofAt_comp (D := D) (U := []) (V := [a, a]) (X := []) (at_ocomp (at_cupMap a) (at_symMap a a))
    (at_oadj (at_cupMap a))
  rw [loopW, coev_eq, sym, hev]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ofAt (oadj laws (D.cupMap a)) (at_oadj (at_cupMap a))) hc1.symm).trans
      (hc2.symm.trans (ofAt_congr (loopMap_eq a).symm _ _)))

end AtomWord

end SymPlGH.Evaluation.Odd.Record
