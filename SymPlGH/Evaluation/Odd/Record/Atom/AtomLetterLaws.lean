module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomBraiding

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of the whole letters at an atom

Lemma 15.16 (the lifted products, units and crossings), Lemma 15.17 (the
structure maps are neutral; the category at an atom), Lemma 15.24 (the loops of a letter).

The product and the unit of the whole type of a piece, cut by the atom (`AtomDatum.mulMap`, `AtomDatum.unitMap`, in
the form of the reading of the product and the unit of a reading at an atom), are neutral maps at the atom. From the
laws of the whole lifts (`WholeLifts.Laws`: associativity, the unit laws, the Frobenius law and the loops `m m^† = b`,
`u^† u = b` on the incidence) they satisfy, at the atom, associativity, the unit laws, the Frobenius law, the loop
`m m^† = b` and, when the atom lies in the incidence of the type, `u^† u = b` (`AtomDatum.mulMap_assoc`, `mulMap_unitL`,
`mulMap_unitR`, `mulMap_frob`, `mulMap_loop`, `unitMap_norm`). In the neutral category at the atom these are the
laws of an algebra object (`AtomWord.letter_unitL`, `letter_unitR`, `letter_assoc`, `letter_frob`, `letter_loop`,
`letter_unitNorm`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- Scalar multiples of heterogeneously equal maps along equal words are heterogeneously equal. -/
theorem RecordDatum.heq_smul_of_heq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (c : L.K)
    {f : R.OMap u v} {f' : R.OMap u' v'} (h : HEq f f') : HEq (c • f) (c • f') := by
  subst hu hv
  cases eq_of_heq h
  rfl

namespace AtomDatum

variable {D : AtomDatum laws}

variable (D) in
/-- **The product of the whole letter of a piece at the atom**, in the form of the reading of the product. -/
def mulMap (a : Fin D.p) : R.OMap (D.wd [a, a]) (D.wd [a]) :=
  ocut R D.ev (ocast R (D.W.wword_map_pair D.ty a a).symm (D.W.wword_map_single D.ty a).symm (D.W.mul (D.ty a)))

variable (D) in
/-- **The unit of the whole letter of a piece at the atom**, in the form of the reading of the unit. -/
def unitMap (a : Fin D.p) : R.OMap (D.wd []) (D.wd [a]) :=
  ocut R D.ev (ocast R rfl (D.W.wword_map_single D.ty a).symm (D.W.unit (D.ty a)))

/-- The uncut product. -/
abbrev mul₀ (a : Fin D.p) : R.OMap (D.wd [a, a]) (D.wd [a]) :=
  ocast R (D.W.wword_map_pair D.ty a a).symm (D.W.wword_map_single D.ty a).symm (D.W.mul (D.ty a))

/-- The uncut unit. -/
abbrev unit₀ (a : Fin D.p) : R.OMap (D.wd []) (D.wd [a]) :=
  ocast R rfl (D.W.wword_map_single D.ty a).symm (D.W.unit (D.ty a))

/-- The multiplication map of a letter is the cut of its multiplication by the atom. -/
theorem mulMap_eq (a : Fin D.p) : D.mulMap a = ocut R D.ev (mul₀ (D := D) a) := rfl

/-- The unit map of a letter is the cut of its unit by the atom. -/
theorem unitMap_eq (a : Fin D.p) : D.unitMap a = ocut R D.ev (unit₀ (D := D) a) := rfl

/-- The multiplication of a letter is a bimodule map. -/
theorem obimod_mul₀ (a : Fin D.p) : R.OBimod laws (mul₀ (D := D) a) := obimod_ocast _ _ (D.hW.obimod_mul _)

/-- The unit of a letter is a bimodule map. -/
theorem obimod_unit₀ (a : Fin D.p) : R.OBimod laws (unit₀ (D := D) a) := obimod_ocast _ _ (D.hW.obimod_unit _)

/-- The multiplication map of a letter lies in the neutral category at the atom. -/
theorem at_mulMap (a : Fin D.p) : D.At (D.mulMap a) :=
  ⟨neutralMap_ocut D.hW D.e_scalar (neutralMap_mul D.hW _), by rw [mulMap, ocut_ocut laws, D.e_idem]⟩

/-- The unit map of a letter lies in the neutral category at the atom. -/
theorem at_unitMap (a : Fin D.p) : D.At (D.unitMap a) :=
  ⟨neutralMap_ocut D.hW D.e_scalar (neutralMap_unit D.hW _), by rw [unitMap, ocut_ocut laws, D.e_idem]⟩

/-- The multiplication of a letter absorbs the projection of its source word. -/
theorem mul₀_proj (a : Fin D.p) : ocomp laws (mul₀ (D := D) a) (πw (D := D) [a, a]) = mul₀ (D := D) a :=
  ocomp_projWord_of_neutral D.hW (neutralMap_mul D.hW (D.ty a))

/-- The multiplication of a letter is the multiplication of its type. -/
theorem heq_mul₀ (a : Fin D.p) : HEq (mul₀ (D := D) a) (D.W.mul (D.ty a)) := heq_ocast _ _ _

/-- The unit of a letter is the unit of its type. -/
theorem heq_unit₀ (a : Fin D.p) : HEq (unit₀ (D := D) a) (D.W.unit (D.ty a)) := heq_ocast _ _ _

/-- The projection of a one-letter word is the projection of the word of its type. -/
theorem heq_π₁ (a : Fin D.p) : HEq (πw (D := D) [a]) (D.W.proj (D.ty a)) := heq_projWord_single D.hW (D.ty a)

/-- The word of the empty list of letters is empty. -/
theorem wd_nil : D.wd [] = [] := rfl

/-- The word of a one-letter list is the word of the type of the letter. -/
theorem wd_one (a : Fin D.p) : D.wd [a] = D.W.word (D.ty a) := by simp [wword]

/-- The word of a two-letter list is the concatenation of the words of their types. -/
theorem wd_two (a c : Fin D.p) : D.wd [a, c] = D.W.word (D.ty a) ++ D.W.word (D.ty c) := by simp [wword]

/-- The word of `[a, a, a]` is the word of the type of `a` three times, associated to the left. -/
theorem wd_three (a : Fin D.p) :
    D.wd [a, a, a] = (D.W.word (D.ty a) ++ D.W.word (D.ty a)) ++ D.W.word (D.ty a) := by simp [wword]

/-- The word of `[a, a, a]` is the word of the type of `a` three times, associated to the right. -/
theorem wd_three' (a : Fin D.p) :
    D.wd [a, a, a] = D.W.word (D.ty a) ++ (D.W.word (D.ty a) ++ D.W.word (D.ty a)) := by simp [wword]

/-- The adjoint of the multiplication map is the cut of the adjoint of the multiplication. -/
theorem oadj_mulMap (a : Fin D.p) : oadj laws (D.mulMap a) = ocut R D.ev (oadj laws (mul₀ (D := D) a)) := by
  rw [mulMap, oadj_ocut laws D.e_central _ (obimod_mul₀ a).2.1, D.e_star]

/-- The adjoint of the unit map is the cut of the adjoint of the unit. -/
theorem oadj_unitMap (a : Fin D.p) : oadj laws (D.unitMap a) = ocut R D.ev (oadj laws (unit₀ (D := D) a)) := by
  rw [unitMap, oadj_ocut laws D.e_central _ (obimod_unit₀ a).2.1, D.e_star]

/-! ### The laws at the atom -/

/-- **The left unit law at the atom.** -/
theorem mulMap_unitL (a : Fin D.p) : ocomp laws (D.mulMap a) (tens (D.unitMap a) (D.idm [a])) = D.idm [a] := by
  have hT : tens (D.unitMap a) (D.idm [a]) = ocut R D.ev (tens (unit₀ (D := D) a) (πw (D := D) [a])) := by
    rw [unitMap, idm_eq, tens_ocut_left, tens_ocut_right (obimod_unit₀ a) (ocomp_oid_right laws _) _
      (leftLinear_projWord D.hW _), ocut_ocut laws, D.e_idem]
  rw [hT, mulMap, ocomp_cut_cut D _ _ (obimod_mul₀ a), idm_eq]
  congr 1
  apply eq_of_heq
  refine (heq_ocomp (wd_one a) (wd_two a a) (wd_one a) (heq_mul₀ a) ((heq_tens _ _).trans
    (heq_otensor wd_nil (wd_one a) (wd_one a) (wd_one a) (heq_unit₀ a) (heq_π₁ a)))).trans ?_
  rw [D.hW.unit_mul]
  exact (heq_π₁ a).symm

/-- **The right unit law at the atom.** -/
theorem mulMap_unitR (a : Fin D.p) : ocomp laws (D.mulMap a) (tens (D.idm [a]) (D.unitMap a)) = D.idm [a] := by
  have hT : tens (D.idm [a]) (D.unitMap a) = ocut R D.ev (tens (πw (D := D) [a]) (unit₀ (D := D) a)) := by
    rw [unitMap, idm_eq, tens_ocut_left, tens_ocut_right (obimod_projWord D.hW _) (projWord_idem D.hW _) _
      (obimod_unit₀ a).1, ocut_ocut laws, D.e_idem]
  rw [hT, mulMap, ocomp_cut_cut D _ _ (obimod_mul₀ a), idm_eq]
  congr 1
  apply eq_of_heq
  refine (heq_ocomp (by simp [wword]) (wd_two a a) (wd_one a) (heq_mul₀ a) ((heq_tens _ _).trans
    ((heq_otensor (wd_one a) (wd_one a) wd_nil (wd_one a) (heq_π₁ a) (heq_unit₀ a)).trans
      (heq_ocast (List.append_nil _) rfl _).symm))).trans ?_
  rw [D.hW.mul_unit]
  exact (heq_π₁ a).symm

/-- **Associativity at the atom.** -/
theorem mulMap_assoc (a : Fin D.p) :
    ocomp laws (D.mulMap a) (tens (D.mulMap a) (D.idm [a])) =
      ocomp laws (D.mulMap a) (tens (D.idm [a]) (D.mulMap a)) := by
  have hL : tens (D.mulMap a) (D.idm [a]) = ocut R D.ev (tens (mul₀ (D := D) a) (πw (D := D) [a])) := by
    rw [mulMap, idm_eq, tens_ocut_left, tens_ocut_right (obimod_mul₀ a) (mul₀_proj a) _
      (leftLinear_projWord D.hW _), ocut_ocut laws, D.e_idem]
  have hR : tens (D.idm [a]) (D.mulMap a) = ocut R D.ev (tens (πw (D := D) [a]) (mul₀ (D := D) a)) := by
    rw [mulMap, idm_eq, tens_ocut_left, tens_ocut_right (obimod_projWord D.hW _) (projWord_idem D.hW _) _
      (obimod_mul₀ a).1, ocut_ocut laws, D.e_idem]
  rw [hL, hR, mulMap, ocomp_cut_cut D _ _ (obimod_mul₀ a), ocomp_cut_cut D _ _ (obimod_mul₀ a)]
  congr 1
  apply eq_of_heq
  refine (heq_ocomp (wd_three a) (wd_two a a) (wd_one a) (heq_mul₀ a) ((heq_tens _ _).trans
    (heq_otensor (wd_two a a) (wd_one a) (wd_one a) (wd_one a) (heq_mul₀ a) (heq_π₁ a)))).trans ?_
  rw [D.hW.mul_assoc]
  exact (heq_ocomp (wd_three a) (wd_two a a) (wd_one a) (heq_mul₀ a) ((heq_tens _ _).trans
    ((heq_otensor (wd_one a) (wd_one a) (wd_two a a) (wd_one a) (heq_π₁ a) (heq_mul₀ a)).trans
      (heq_ocast (List.append_assoc _ _ _).symm rfl _).symm))).symm

/-- **The Frobenius law at the atom.** -/
theorem mulMap_frob (a : Fin D.p) :
    ocomp laws (tens (U := [a, a]) (V := [a]) (U' := [a]) (V' := [a]) (D.mulMap a) (D.idm [a]))
        (tens (U := [a]) (V := [a]) (U' := [a]) (V' := [a, a]) (D.idm [a]) (oadj laws (D.mulMap a))) =
      ocomp laws (oadj laws (D.mulMap a)) (D.mulMap a) := by
  have hL : tens (D.mulMap a) (D.idm [a]) = ocut R D.ev (tens (mul₀ (D := D) a) (πw (D := D) [a])) := by
    rw [mulMap, idm_eq, tens_ocut_left, tens_ocut_right (obimod_mul₀ a) (mul₀_proj a) _
      (leftLinear_projWord D.hW _), ocut_ocut laws, D.e_idem]
  have hR : tens (D.idm [a]) (oadj laws (D.mulMap a)) =
      ocut R D.ev (tens (πw (D := D) [a]) (oadj laws (mul₀ (D := D) a))) := by
    rw [oadj_mulMap, idm_eq, tens_ocut_left, tens_ocut_right (obimod_projWord D.hW _) (projWord_idem D.hW _) _
      (leftLinear_oadj laws _), ocut_ocut laws, D.e_idem]
  rw [hL, hR, ocomp_cut_cut D (tens (mul₀ (D := D) a) (πw (D := D) [a])) _
      (obimod_ocast _ _ (obimod_otensor (obimod_mul₀ a) (obimod_projWord D.hW _))),
    oadj_mulMap, mulMap, ocomp_cut_cut D _ _ (obimod_oadj laws (obimod_mul₀ a))]
  congr 1
  apply eq_of_heq
  refine (heq_ocomp (wd_two a a) (wd_three a) (wd_two a a) ((heq_tens _ _).trans
    (heq_otensor (wd_two a a) (wd_one a) (wd_one a) (wd_one a) (heq_mul₀ a) (heq_π₁ a)))
    ((heq_tens _ _).trans ((heq_otensor (wd_one a) (wd_one a) (wd_one a) (wd_two a a) (heq_π₁ a)
      (heq_oadj (wd_two a a) (wd_one a) (heq_mul₀ a))).trans
        (heq_ocast rfl (List.append_assoc _ _ _).symm _).symm))).trans ?_
  rw [D.hW.frobenius]
  exact (heq_ocomp (wd_two a a) (wd_one a) (wd_two a a) (heq_oadj (wd_two a a) (wd_one a) (heq_mul₀ a))
    (heq_mul₀ a)).symm

/-- **The loop of the product at the atom**: `m m^† = b`. -/
theorem mulMap_loop (a : Fin D.p) :
    ocomp laws (D.mulMap a) (oadj laws (D.mulMap a)) = (D.W.dim (D.ty a) : L.K) • D.idm [a] := by
  rw [oadj_mulMap, mulMap, ocomp_cut_cut D _ _ (obimod_mul₀ a), idm_eq, ← ocut_smul]
  congr 1
  apply eq_of_heq
  refine (heq_ocomp (wd_one a) (wd_two a a) (wd_one a) (heq_mul₀ a)
    (heq_oadj (wd_two a a) (wd_one a) (heq_mul₀ a))).trans ?_
  rw [D.hW.loop_mul]
  exact heq_smul_of_heq (wd_one a).symm (wd_one a).symm _ (heq_π₁ a).symm

/-- **The norm of the unit at the atom**: `u^† u = b`, when the atom lies in the incidence of the type. -/
theorem unitMap_norm (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) :
    ocomp laws (oadj laws (D.unitMap a)) (D.unitMap a) = (D.W.dim (D.ty a) : L.K) • D.idm [] := by
  rw [oadj_unitMap, unitMap, ocomp_cut_cut D _ _ (obimod_oadj laws (obimod_unit₀ a)), idm_eq]
  have e : ocomp laws (oadj laws (unit₀ (D := D) a)) (unit₀ (D := D) a) =
      (D.W.dim (D.ty a) : L.K) • ocut R (D.W.inc (D.ty a)) (oid laws (D.wd [])) := by
    apply eq_of_heq
    refine (heq_ocomp wd_nil (wd_one a) wd_nil (heq_oadj wd_nil (wd_one a) (heq_unit₀ a)) (heq_unit₀ a)).trans ?_
    rw [D.hW.loop_unit]
    exact HEq.rfl
  rw [e, ocut_smul, ocut_ocut laws, hinc]
  rfl

end AtomDatum

namespace AtomWord

open AtomDatum

variable {D : AtomDatum laws}

/-- **The product of the letter algebra of a piece** at the atom. -/
def mul (a : Fin D.p) : letter a ⊗ letter a ⟶ letter (D := D) a := ofAt (D.mulMap a) (at_mulMap a)

/-- **The unit of the letter algebra of a piece** at the atom. -/
def unit (a : Fin D.p) : 𝟙_ (AtomWord laws D) ⟶ letter a := ofAt (D.unitMap a) (at_unitMap a)

/-- Right whiskering of the map attached to a neutral map is the map attached to its tensor product with an identity.
-/
theorem whiskerRight_ofAt {U V : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) (X : AtomWord laws D) :
    (ofAt f hf ▷ X : (⟨U⟩ : AtomWord laws D) ⊗ X ⟶ (⟨V⟩ : AtomWord laws D) ⊗ X) =
      ofAt (tens f (D.idm X.word)) (at_tens hf (D.at_idm X.word)) :=
  hom_ext (rd_tensor hf (D.at_idm X.word)).symm

/-- Left whiskering of the map attached to a neutral map is the map attached to the tensor product of an identity with
it. -/
theorem whiskerLeft_ofAt (X : AtomWord laws D) {U V : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) :
    (X ◁ ofAt f hf : X ⊗ (⟨U⟩ : AtomWord laws D) ⟶ X ⊗ (⟨V⟩ : AtomWord laws D)) =
      ofAt (tens (D.idm X.word) f) (at_tens (D.at_idm X.word) hf) :=
  hom_ext (rd_tensor (D.at_idm X.word) hf).symm

/-- **The left unit law of a letter algebra.** -/
theorem letter_unitL (a : Fin D.p) :
    (λ_ (letter a)).inv ≫ (unit a ▷ letter a) ≫ mul a = 𝟙 (letter (D := D) a) := by
  have h0 : (λ_ (letter (D := D) a)).inv = 𝟙 _ := rfl
  have hc := ofAt_comp (D := D) (U := [] ++ [a]) (V := [a] ++ [a]) (X := [a])
    (at_tens (at_unitMap a) (D.at_idm [a])) (at_mulMap a)
  rw [h0, Category.id_comp, unit, whiskerRight_ofAt]
  exact hc.symm.trans ((ofAt_congr (mulMap_unitL a) _ _).trans (ofAt_idm [a]))

/-- **The right unit law of a letter algebra.** -/
theorem letter_unitR (a : Fin D.p) :
    (ρ_ (letter a)).inv ≫ (letter a ◁ unit a) ≫ mul a = 𝟙 (letter (D := D) a) := by
  have h0 : (ρ_ (letter (D := D) a)).inv = 𝟙 _ := rfl
  have hc := ofAt_comp (D := D) (U := [a] ++ []) (V := [a] ++ [a]) (X := [a])
    (at_tens (D.at_idm [a]) (at_unitMap a)) (at_mulMap a)
  rw [h0, Category.id_comp, unit, whiskerLeft_ofAt]
  exact hc.symm.trans ((ofAt_congr (mulMap_unitR a) _ _).trans (ofAt_idm [a]))

/-- **Associativity of a letter algebra.** -/
theorem letter_assoc (a : Fin D.p) :
    (mul a ▷ letter a) ≫ mul a = (α_ (letter a) (letter a) (letter a)).hom ≫ (letter a ◁ mul a) ≫ mul (D := D) a := by
  have h0 : (α_ (letter (D := D) a) (letter a) (letter a)).hom = 𝟙 _ := rfl
  have hc1 := ofAt_comp (D := D) (U := [a, a] ++ [a]) (V := [a] ++ [a]) (X := [a])
    (at_tens (at_mulMap a) (D.at_idm [a])) (at_mulMap a)
  have hc2 := ofAt_comp (D := D) (U := [a] ++ [a, a]) (V := [a] ++ [a]) (X := [a])
    (at_tens (D.at_idm [a]) (at_mulMap a)) (at_mulMap a)
  rw [h0, Category.id_comp, mul, whiskerRight_ofAt, whiskerLeft_ofAt]
  exact hc1.symm.trans ((ofAt_congr (mulMap_assoc a) _ _).trans hc2)

/-- The dagger of the multiplication of a letter is the map attached to the adjoint of its multiplication. -/
theorem adjoint_mul (a : Fin D.p) :
    monoidalDagger.adjoint (mul (D := D) a) = ofAt (oadj laws (D.mulMap a)) (at_oadj (at_mulMap a)) :=
  adjoint_ofAt (at_mulMap a)

/-- The dagger of the unit of a letter is the map attached to the adjoint of its unit. -/
theorem adjoint_unit (a : Fin D.p) :
    monoidalDagger.adjoint (unit (D := D) a) = ofAt (oadj laws (D.unitMap a)) (at_oadj (at_unitMap a)) :=
  adjoint_ofAt (at_unitMap a)

/-- **The Frobenius law of a letter algebra.** -/
theorem letter_frob (a : Fin D.p) :
    (letter a ◁ monoidalDagger.adjoint (mul a)) ≫ (α_ (letter a) (letter a) (letter a)).inv ≫ (mul a ▷ letter a) =
      mul a ≫ monoidalDagger.adjoint (mul (D := D) a) := by
  have h0 : (α_ (letter (D := D) a) (letter a) (letter a)).inv = 𝟙 _ := rfl
  have hc1 := ofAt_comp (D := D) (U := [a] ++ [a]) (V := [a] ++ [a, a]) (X := [a] ++ [a])
    (at_tens (U := [a]) (V := [a]) (U' := [a]) (V' := [a, a]) (D.at_idm [a]) (at_oadj (at_mulMap a)))
    (at_tens (U := [a, a]) (V := [a]) (U' := [a]) (V' := [a]) (at_mulMap a) (D.at_idm [a]))
  have hc2 := ofAt_comp (D := D) (U := [a] ++ [a]) (V := [a]) (X := [a] ++ [a])
    (at_mulMap a) (at_oadj (at_mulMap a))
  rw [h0, Category.id_comp, adjoint_mul, mul, whiskerLeft_ofAt, whiskerRight_ofAt]
  exact hc1.symm.trans ((ofAt_congr (mulMap_frob a) _ _).trans hc2)

/-- **The loop of the product of a letter algebra**: `m m^† = b`. -/
theorem letter_loop (a : Fin D.p) :
    monoidalDagger.adjoint (mul a) ≫ mul a = ((D.W.dim (D.ty a) : ℕ) : ℂ) • 𝟙 (letter (D := D) a) := by
  have hc := ofAt_comp (D := D) (U := [a]) (V := [a] ++ [a]) (X := [a]) (at_oadj (at_mulMap a)) (at_mulMap a)
  rw [adjoint_mul, mul]
  refine hc.symm.trans ((ofAt_congr (mulMap_loop a) _ (at_smul _ (D.at_idm [a]))).trans ?_)
  rw [ofAt_smul _ (D.at_idm [a]), ofAt_idm, map_natCast]

/-- **The norm of the unit of a letter algebra**: `u^† u = b`, when the atom lies in the incidence of the type. -/
theorem letter_unitNorm (a : Fin D.p) (hinc : R.prod D.ev (D.W.inc (D.ty a)) = D.ev) :
    unit a ≫ monoidalDagger.adjoint (unit a) = ((D.W.dim (D.ty a) : ℕ) : ℂ) • 𝟙 (𝟙_ (AtomWord laws D)) := by
  have hc := ofAt_comp (D := D) (U := []) (V := [a]) (X := []) (at_unitMap a) (at_oadj (at_unitMap a))
  rw [adjoint_unit, unit]
  refine hc.symm.trans ((ofAt_congr (unitMap_norm a hinc) _ (at_smul _ (D.at_idm []))).trans ?_)
  rw [ofAt_smul _ (D.at_idm []), ofAt_idm, map_natCast]
  rfl

end AtomWord

end SymPlGH.Evaluation.Odd.Record
