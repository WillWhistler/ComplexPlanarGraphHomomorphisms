module

public import SymPlGH.Evaluation.Odd.Record.Atom.AtomMonoidal
public import SymPlGH.Decision.Spaces.Sharp.WordCat
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

@[expose] public section

attribute [local simp] Function.swap

/-!
# The half-braidings of the letters of the neutral category at an atom

Lemma 15.17 (with the symmetry by cabling the pieces form a symmetric verification category; the neutral
maps are the maps that every whole type passes), Lemma 15.16 (the crossings of the lifts are
unitary with inverse the opposite crossing), Section 43 (central symmetric letters and their words).

The crossing of a whole type with a word of whole types (`WholeLifts.crossT`, the cable of the crossings of the types)
is a neutral map (`WholeLifts.neutralMap_crossT`): it absorbs the range projections of its source and lands in those of
its target (`crossT_proj_both`, `projWord_crossT`), and every whole type passes it, through its passage form
(`crossT_eq_pass`). The crossing with a joined word is the cable of the crossings with the parts, on the range
projections (`WholeLifts.crossT_append_eq`).

For a piece `a`, the half-braiding of the letter `[a]` past a word `Y` of the neutral category at an atom is the
crossing of the whole type of `a` with the word of `Y`, cut by the atom (`AtomWord.hb`). It is natural for every map of
the category: on a neutral map this is the neutrality `s_{t,X'} (1 ⊗ f) = (f ⊗ 1) s_{t,X}` itself
(`AtomDatum.hbMap_natural`). It is compatible with the tensor product of words and with the unit, unitary, and the
half-braidings of two letters are mutually inverse (`cross_inv`), so the letters are central symmetric letters
(`AtomWord.centralLetters`). The half-braiding past one letter is the crossing of the two whole types
(`AtomWord.hb_letter`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws} (hW : W.Laws)
include hW

/-- **The crossing with a word absorbs the range projections of its source.** -/
theorem crossT_proj_both (t : W.T) (U : List W.T) :
    ocomp laws (W.crossT t U) (otensor laws (W.proj t) (W.projWord U)) = W.crossT t U := by
  rw [crossT_eq_pass hW, ← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj t)
    (obimod_projWord hW U), hW.proj_idem, projWord_idem hW]

/-- **The crossing with a word lands in the range projections of its target.** -/
theorem projWord_crossT (t : W.T) (U : List W.T) :
    ocomp laws (otensor laws (W.projWord U) (W.proj t)) (W.crossT t U) = W.crossT t U := by
  rw [crossT_eq_pass hW, passes_projWord hW t U, ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _
    (obimod_projWord hW U) (hW.obimod_proj t), projWord_idem hW, hW.proj_idem]

/-- The crossing with a word absorbs the range projection of the word on its source. -/
theorem crossT_oid_projWord (t : W.T) (U : List W.T) :
    ocomp laws (W.crossT t U) (otensor laws (oid laws (W.word t)) (W.projWord U)) = W.crossT t U := by
  conv_lhs => rw [← crossT_proj_left hW t U]
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
    ocomp_oid_left laws _ (leftLinear_projWord hW U), crossT_proj_both hW]

/-- **The crossing with a word is a neutral map** (Lemmas 15.16 and 15.17). -/
theorem neutralMap_crossT (t : W.T) (U : List W.T) :
    W.NeutralMap (U := t :: U) (U' := U ++ [t])
      (ocast R (W.wword_cons t U).symm (by simp [wword]) (W.crossT t U)) := by
  have hp := hW.obimod_proj t
  have hπ := obimod_projWord hW U
  refine neutralMap_of_passes hW (obimod_ocast _ _ (obimod_crossT hW t U)) ?_ ?_ fun s => ?_
  · apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
      ((heq_projWord_append hW U [t]).trans (heq_otensor rfl rfl (wword_single t) (wword_single t) HEq.rfl
        (heq_projWord_single hW t))) (heq_ocast _ _ _)).trans ?_
    rw [projWord_crossT hW]
    exact (heq_ocast _ _ _).symm
  · apply eq_of_heq
    refine (heq_ocomp (W.wword_cons t U) (W.wword_cons t U) (by simp [wword]) (heq_ocast _ _ _)
      (W.heq_projWord_cons t U)).trans ?_
    rw [crossT_proj_both hW]
    exact (heq_ocast _ _ _).symm
  · rw [crossT_eq_pass hW]
    exact passes_ocast _ _ (passes_ocomp hW (obimod_passPhys hW t _) (obimod_otensor hp hπ)
      (passes_passPhys hW s t _) (passes_otensor hW hp hπ (passes_proj hW s t) (passes_projWord hW s U)))

/-- **The crossing with a joined word is the cable of the crossings with the parts**, on the range projections. -/
theorem crossT_append_eq (t : W.T) (U V : List W.T) :
    ocomp laws (otensor laws (oid laws (W.wword U)) (W.crossT t V))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.crossT t U) (oid laws (W.wword V)))) =
      ocomp laws (otensor laws (W.projWord U) (W.crossT t V))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.crossT t U) (W.projWord V))) := by
  have hcU := obimod_crossT hW t U
  have hcV := obimod_crossT hW t V
  have hπU := obimod_projWord hW U
  have hπV := obimod_projWord hW V
  have e1 : otensor laws (W.crossT t U) (oid laws (W.wword V)) =
      ocomp laws (otensor laws (otensor laws (W.projWord U) (W.proj t)) (oid laws (W.wword V)))
        (otensor laws (W.crossT t U) (oid laws (W.wword V))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hcU (obimod_oid laws _), projWord_crossT hW, ocomp_oid_right]
  have e2 : ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
      (otensor laws (otensor laws (W.projWord U) (W.proj t)) (oid laws (W.wword V))) =
      otensor laws (W.projWord U) (otensor laws (W.proj t) (oid laws (W.wword V))) := by
    rw [otensor_assoc, ocast_ocast]; rfl
  have e3 : ocomp laws (otensor laws (oid laws (W.wword U)) (W.crossT t V))
      (otensor laws (W.projWord U) (otensor laws (W.proj t) (oid laws (W.wword V)))) =
      otensor laws (W.projWord U) (W.crossT t V) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hπU hcV, ocomp_oid_left laws _ hπU.1, crossT_proj_left hW]
  have f1 : otensor laws (W.crossT t U) (W.projWord V) =
      ocomp laws (otensor laws (oid laws (W.wword U ++ W.word t)) (W.projWord V))
        (otensor laws (W.crossT t U) (oid laws (W.wword V))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hcU hπV, ocomp_oid_left laws _ hcU.1, ocomp_oid_right]
  have f2 : ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
      (otensor laws (oid laws (W.wword U ++ W.word t)) (W.projWord V)) =
      otensor laws (oid laws (W.wword U)) (otensor laws (oid laws (W.word t)) (W.projWord V)) := by
    rw [← otensor_oid_oid, otensor_assoc, ocast_ocast]; rfl
  have f3 : ocomp laws (otensor laws (W.projWord U) (W.crossT t V))
      (otensor laws (oid laws (W.wword U)) (otensor laws (oid laws (W.word t)) (W.projWord V))) =
      otensor laws (W.projWord U) (W.crossT t V) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hcV, ocomp_oid_right, crossT_oid_projWord hW]
  have hL : ocomp laws (otensor laws (oid laws (W.wword U)) (W.crossT t V))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.crossT t U) (oid laws (W.wword V)))) =
      ocomp laws (otensor laws (W.projWord U) (W.crossT t V))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.crossT t U) (oid laws (W.wword V)))) := by
    conv_lhs => rw [e1, ocast_ocomp laws _ (List.append_assoc _ _ _) _, e2, ocomp_assoc, e3]
  have hR : ocomp laws (otensor laws (W.projWord U) (W.crossT t V))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.crossT t U) (W.projWord V))) =
      ocomp laws (otensor laws (W.projWord U) (W.crossT t V))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.crossT t U) (oid laws (W.wword V)))) := by
    conv_lhs => rw [f1, ocast_ocomp laws _ (List.append_assoc _ _ _) _, f2, ocomp_assoc, f3]
  rw [hL, hR]

end RecordDatum.WholeLifts

open RecordDatum.WholeLifts

namespace AtomDatum

variable {D : AtomDatum laws}

/-! ### Cuts by the atom -/

variable (D) in
/-- Composition commutes with the cut by the atom, for bimodule maps. -/
theorem ocomp_cut_cut {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v) (hg : R.OBimod laws g) :
    ocomp laws (ocut R D.ev g) (ocut R D.ev f) = ocut R D.ev (ocomp laws g f) := by
  rw [← ocut_ocomp, ocomp_ocut_right laws D.e_central _ _ hg.1 hg.2.1, ocut_ocut laws, D.e_idem]

/-- Tensoring with a map cut by the atom on the left is cutting the tensor product. -/
theorem tens_ocut_left {U V U' V' : List (Fin D.p)} (f : R.OMap (D.wd U) (D.wd V)) (g : R.OMap (D.wd U') (D.wd V')) :
    tens (ocut R D.ev f) g = ocut R D.ev (tens f g) := by
  rw [tens, tens, otensor_ocut_left laws D.e_central, ocut_ocast]

/-- Tensoring with a map cut by the atom on the right is cutting the tensor product, for a bimodule map that absorbs
the projection of its source word. -/
theorem tens_ocut_right {U V U' V' : List (Fin D.p)} {f : R.OMap (D.wd U) (D.wd V)} (hf : R.OBimod laws f)
    (hfπ : ocomp laws f (D.W.projWord (U.map D.ty)) = f) (g : R.OMap (D.wd U') (D.wd V')) (hg : R.LeftLinear g) :
    tens f (ocut R D.ev g) = ocut R D.ev (tens f g) := by
  rw [tens, tens, otensor_ocut_right_of_proj D.hW D.e_scalar hf hfπ g hg, ocut_ocast]

/-- The word of `a :: Y` is the word of the type of `a` followed by the word of `Y`. -/
theorem wd_cons (a : Fin D.p) (Y : List (Fin D.p)) :
    D.wd ([a] ++ Y) = D.W.word (D.ty a) ++ D.W.wword (Y.map D.ty) := by
  simp [wword]

/-- The word of `Y ++ [a]` is the word of `Y` followed by the word of the type of `a`. -/
theorem wd_snoc (a : Fin D.p) (Y : List (Fin D.p)) :
    D.wd (Y ++ [a]) = D.W.wword (Y.map D.ty) ++ D.W.word (D.ty a) := by
  simp [wword]

variable (D) in
/-- The crossing of the whole type of a piece with the word of a word of pieces. -/
def crossMap (a : Fin D.p) (Y : List (Fin D.p)) : R.OMap (D.wd ([a] ++ Y)) (D.wd (Y ++ [a])) :=
  ocast R (wd_cons a Y).symm (wd_snoc a Y).symm (D.W.crossT (D.ty a) (Y.map D.ty))

variable (D) in
/-- **The cabled crossing of a letter with a word at the atom.** -/
def hbMap (a : Fin D.p) (Y : List (Fin D.p)) : R.OMap (D.wd ([a] ++ Y)) (D.wd (Y ++ [a])) :=
  ocut R D.ev (D.crossMap a Y)

/-- The crossing map of `a` past `Y` is the crossing of the types of `a` and `Y`. -/
theorem heq_crossMap (a : Fin D.p) (Y : List (Fin D.p)) : HEq (D.crossMap a Y) (D.W.crossT (D.ty a) (Y.map D.ty)) :=
  heq_ocast _ _ _

/-- The crossing map of a letter past a word is a bimodule map. -/
theorem obimod_crossMap (a : Fin D.p) (Y : List (Fin D.p)) : R.OBimod laws (D.crossMap a Y) :=
  obimod_ocast _ _ (obimod_crossT D.hW _ _)

/-- The crossing map of a letter past a word is neutral. -/
theorem neutralMap_crossMap (a : Fin D.p) (Y : List (Fin D.p)) :
    D.W.NeutralMap (U := ([a] ++ Y).map D.ty) (U' := (Y ++ [a]).map D.ty) (D.crossMap a Y) :=
  neutralMap_of_heq (by simp) (by simp) ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
    (neutralMap_crossT D.hW (D.ty a) (Y.map D.ty))

/-- The half-braiding map of a letter past a word lies in the neutral category at the atom. -/
theorem at_hbMap (a : Fin D.p) (Y : List (Fin D.p)) : D.At (D.hbMap a Y) :=
  ⟨neutralMap_ocut D.hW D.e_scalar (neutralMap_crossMap a Y), by rw [hbMap, ocut_ocut laws, D.e_idem]⟩

/-- The range projection of a word of pieces, uncut. -/
abbrev πw (U : List (Fin D.p)) : R.OMap (D.wd U) (D.wd U) := D.W.projWord (U.map D.ty)

/-- The identity map of a word in the neutral category at the atom is the cut of the projection of the word. -/
theorem idm_eq (U : List (Fin D.p)) : D.idm U = ocut R D.ev (πw (D := D) U) := rfl

/-- **The half-braidings are natural** (Section 15): on a neutral map this is its neutrality. -/
theorem hbMap_natural (a : Fin D.p) {U V : List (Fin D.p)} {g : R.OMap (D.wd U) (D.wd V)} (hg : D.At g) :
    ocomp laws (D.hbMap a V) (tens (D.idm [a]) g) = ocomp laws (tens g (D.idm [a])) (D.hbMap a U) := by
  have hgπ : ocomp laws g (πw (D := D) U) = g := ocomp_projWord_of_neutral D.hW hg.1
  have hπ := obimod_projWord D.hW ([a].map D.ty)
  have hL : tens (D.idm [a]) g = ocut R D.ev (tens (πw (D := D) [a]) g) := by
    rw [idm_eq, tens_ocut_left]
  have hR : tens g (D.idm [a]) = ocut R D.ev (tens g (πw (D := D) [a])) := by
    rw [idm_eq, tens_ocut_right hg.1.1 hgπ _ (leftLinear_projWord D.hW _)]
  rw [hL, hR, hbMap, hbMap, ocomp_cut_cut D (D.crossMap a V) _ (obimod_crossMap a V),
    ocomp_cut_cut D (tens g (πw (D := D) [a])) _ (obimod_ocast _ _ (obimod_otensor hg.1.1 hπ))]
  congr 1
  apply eq_of_heq
  have hs : HEq (πw (D := D) [a]) (D.W.proj (D.ty a)) := heq_projWord_single D.hW (D.ty a)
  refine (heq_ocomp (wd_cons a U) (wd_cons a V) (wd_snoc a V) (heq_crossMap a V)
    ((heq_tens _ _).trans (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl hs HEq.rfl))).trans ?_
  rw [hg.1.2.2 (D.ty a)]
  exact (heq_ocomp (wd_cons a U) (wd_snoc a U) (wd_snoc a V) ((heq_tens _ _).trans
    (heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl hs)) (heq_crossMap a U)).symm

/-- **The half-braiding past the empty word is the identity.** -/
theorem hbMap_nil (a : Fin D.p) : D.hbMap a [] = D.idm [a] := by
  rw [hbMap, idm_eq]
  congr 1
  apply eq_of_heq
  exact (heq_crossMap a []).trans ((D.W.heq_crossT_nil _).trans (heq_projWord_single D.hW (D.ty a)).symm)

/-- **The half-braiding past a joined word is the cable of the half-braidings past the parts.** -/
theorem hbMap_append (a : Fin D.p) (U V : List (Fin D.p)) :
    D.hbMap a (U ++ V) =
      ocomp laws (ocast R (by simp [wword]) (by simp [wword]) (tens (D.idm U) (D.hbMap a V)))
        (tens (D.hbMap a U) (D.idm V)) := by
  have hcU := obimod_crossMap a U
  have hπU := obimod_projWord D.hW (U.map D.ty)
  have hA : tens (D.hbMap a U) (D.idm V) = ocut R D.ev (tens (D.crossMap a U) (πw (D := D) V)) := by
    rw [hbMap, idm_eq, tens_ocut_left, tens_ocut_right hcU (ocomp_projWord_of_neutral D.hW (neutralMap_crossMap a U))
      _ (leftLinear_projWord D.hW _), ocut_ocut laws, D.e_idem]
  have hB : tens (D.idm U) (D.hbMap a V) = ocut R D.ev (tens (πw (D := D) U) (D.crossMap a V)) := by
    rw [hbMap, idm_eq, tens_ocut_left, tens_ocut_right hπU (projWord_idem D.hW _) _ (obimod_crossMap a V).1,
      ocut_ocut laws, D.e_idem]
  rw [hA, hB, ← ocut_ocast, ocomp_cut_cut D (ocast R (by simp [wword]) (by simp [wword])
    (tens (πw (D := D) U) (D.crossMap a V))) _ (obimod_ocast _ _ (obimod_ocast _ _ (obimod_otensor hπU
    (obimod_crossMap a V)))), hbMap]
  congr 1
  apply eq_of_heq
  have hX := heq_crossT_append D.hW (D.ty a) (U.map D.ty) (V.map D.ty)
  rw [crossT_append_eq D.hW] at hX
  refine (heq_crossMap a (U ++ V)).trans ((congr_arg_heq (D.W.crossT (D.ty a)) (List.map_append ..)).trans
    (hX.trans ?_))
  exact heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
    ((heq_otensor rfl rfl (wd_cons a V).symm (wd_snoc a V).symm HEq.rfl (heq_crossMap a V).symm).trans
      ((heq_tens _ _).symm.trans (heq_ocast _ _ _).symm))
    ((heq_ocast _ _ _).trans ((heq_otensor (wd_cons a U).symm (wd_snoc a U).symm rfl rfl
      (heq_crossMap a U).symm HEq.rfl).trans (heq_tens _ _).symm))

/-- The adjoint of the half-braiding map is the cut of the adjoint of the crossing map. -/
theorem oadj_hbMap (a : Fin D.p) (Y : List (Fin D.p)) :
    oadj laws (D.hbMap a Y) = ocut R D.ev (oadj laws (D.crossMap a Y)) := by
  rw [hbMap, oadj_ocut laws D.e_central _ (obimod_crossMap a Y).2.1, D.e_star]

/-- **The half-braidings are unitary** (Lemma 15.16). -/
theorem hbMap_unitary (a : Fin D.p) (Y : List (Fin D.p)) :
    ocomp laws (oadj laws (D.hbMap a Y)) (D.hbMap a Y) = D.idm ([a] ++ Y) ∧
      ocomp laws (D.hbMap a Y) (oadj laws (D.hbMap a Y)) = D.idm (Y ++ [a]) := by
  have hc := obimod_crossMap a Y
  constructor
  · rw [oadj_hbMap, hbMap, ocomp_cut_cut D _ _ (obimod_oadj laws hc), idm_eq]
    congr 1
    apply eq_of_heq
    refine (heq_ocomp (wd_cons a Y) (wd_snoc a Y) (wd_cons a Y) (heq_oadj (wd_cons a Y) (wd_snoc a Y)
      (heq_crossMap a Y)) (heq_crossMap a Y)).trans ?_
    rw [(crossT_unitary D.hW (D.ty a) (Y.map D.ty)).1]
    exact (D.W.heq_projWord_cons (D.ty a) (Y.map D.ty)).symm
  · rw [oadj_hbMap, hbMap, ocomp_cut_cut D _ _ hc, idm_eq]
    congr 1
    apply eq_of_heq
    refine (heq_ocomp (wd_snoc a Y) (wd_cons a Y) (wd_snoc a Y) (heq_crossMap a Y)
      (heq_oadj (wd_cons a Y) (wd_snoc a Y) (heq_crossMap a Y))).trans ?_
    rw [(crossT_unitary D.hW (D.ty a) (Y.map D.ty)).2]
    refine HEq.trans ?_ ((congr_arg_heq D.W.projWord (List.map_append ..)).trans (heq_projWord_append D.hW _ _)).symm
    exact heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (heq_projWord_single D.hW _).symm

variable (D) in
/-- **The crossing of the whole letters of two pieces at the atom**, in the form of the reading of the crossings. -/
def symMap (a c : Fin D.p) : R.OMap (D.wd [a, c]) (D.wd [c, a]) :=
  ocut R D.ev (ocast R (D.W.wword_map_pair D.ty a c).symm (D.W.wword_map_pair D.ty c a).symm
    (D.W.cross (D.ty a) (D.ty c)))

/-- The half-braiding of `a` past the one-letter word `[c]` is the symmetry of `a` and `c`. -/
theorem hbMap_single (a c : Fin D.p) : D.hbMap a [c] = D.symMap a c := by
  rw [hbMap, symMap]
  congr 1
  apply eq_of_heq
  exact (heq_crossMap a [c]).trans ((heq_crossT_single D.hW _ _).trans (heq_ocast _ _ _).symm)

/-- **The crossings of two letters are mutually inverse.** -/
theorem symMap_inv (a c : Fin D.p) : ocomp laws (D.symMap c a) (D.symMap a c) = D.idm [a, c] := by
  rw [symMap, symMap, ocomp_cut_cut D _ _ (obimod_ocast _ _ (D.hW.obimod_cross _ _)), idm_eq]
  congr 1
  apply eq_of_heq
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_ocast _ _ _) (heq_ocast _ _ _)).trans ?_
  rw [D.hW.cross_inv]
  exact (heq_projWord_pair D.hW _ _).symm

end AtomDatum

namespace AtomWord

open AtomDatum

variable {D : AtomDatum laws}

/-- The letter `[a]`. -/
abbrev letter (a : Fin D.p) : AtomWord laws D := ⟨[a]⟩

/-- The symmetry of two letters lies in the neutral category at the atom. -/
theorem at_symMap (a c : Fin D.p) : D.At (D.symMap a c) := by
  refine ⟨neutralMap_ocut D.hW D.e_scalar (neutralMap_cross D.hW (D.ty a) (D.ty c)), ?_⟩
  rw [symMap, ocut_ocut laws, D.e_idem]

/-- The symmetry of two letters. -/
def sym (a c : Fin D.p) : letter a ⊗ letter c ⟶ letter c ⊗ letter a := ofAt (D.symMap a c) (at_symMap a c)

/-- **The half-braiding of the letter `[a]` past a word**: the crossing of its whole type, cut by the atom. -/
def hb (a : Fin D.p) (Y : AtomWord laws D) : letter a ⊗ Y ⟶ Y ⊗ letter a := ofAt (D.hbMap a Y.word) (at_hbMap a Y.word)

/-- **The half-braidings are natural for every map of the category.** -/
theorem hb_natural (a : Fin D.p) {Y Y' : AtomWord laws D} (f : Y ⟶ Y') :
    letter a ◁ f ≫ hb a Y' = hb a Y ≫ f ▷ letter a := by
  obtain ⟨x, hx⟩ := f
  apply hom_ext
  change D.tmap (D.rd (D.idm [a]) (D.at_idm [a])) x ≫ D.rd (D.hbMap a Y'.word) (at_hbMap a Y'.word) =
    D.rd (D.hbMap a Y.word) (at_hbMap a Y.word) ≫ D.tmap x (D.rd (D.idm [a]) (D.at_idm [a]))
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [← rd_tensor, ← rd_tensor, ← rd_comp, ← rd_comp]
    exact rd_congr (hbMap_natural a hg) _ _
  | zero => rw [tmap_zero_right, tmap_zero_left, Limits.zero_comp, Limits.comp_zero]
  | add x y _ _ h1 h2 =>
    rw [tmap_add_right, tmap_add_left, Preadditive.add_comp, Preadditive.comp_add, h1, h2]
  | smul c x _ h1 =>
    rw [tmap_smul_right, tmap_smul_left, Linear.smul_comp, Linear.comp_smul, h1]

/-- The half-braiding of a letter past the unit is the unitor comparison. -/
theorem hb_unit (a : Fin D.p) : hb a (𝟙_ (AtomWord laws D)) = (ρ_ _).hom ≫ (λ_ _).inv := by
  rw [rightUnitor_hom', leftUnitor_inv', eqToHom_trans]
  exact (ofAt_congr (hbMap_nil a) _ _).trans (ofAt_idm [a])

/-- Casting the target of a map in the neutral category at the atom keeps it there. -/
theorem at_ocast_tgt {U V : List (Fin D.p)} {Y : AtomWord laws D} (h : (⟨V⟩ : AtomWord laws D) = Y)
    {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) :
    D.At (V := Y.word) (ocast R rfl (congrArg (fun X : AtomWord laws D => D.wd X.word) h) f) := by
  subst h; exact hf

/-- A map of the neutral category followed by an identification of objects is the map with cast target. -/
theorem ofAt_comp_eqToHom {U V : List (Fin D.p)} {Y : AtomWord laws D} {f : R.OMap (D.wd U) (D.wd V)}
    (hf : D.At f) (h : (⟨V⟩ : AtomWord laws D) = Y) :
    ofAt f hf ≫ eqToHom h =
      ofAt (ocast R rfl (congrArg (fun X : AtomWord laws D => D.wd X.word) h) f) (at_ocast_tgt h hf) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  rfl

/-- Casting the source of a map in the neutral category at the atom keeps it there. -/
theorem at_ocast_src {U V : List (Fin D.p)} {Y : AtomWord laws D} (h : Y = (⟨U⟩ : AtomWord laws D))
    {f : R.OMap (D.wd U) (D.wd V)} (hf : D.At f) :
    D.At (U := Y.word) (ocast R (congrArg (fun X : AtomWord laws D => D.wd X.word) h.symm) rfl f) := by
  subst h; exact hf

/-- An identification of objects followed by a map of the neutral category is the map with cast source. -/
theorem eqToHom_comp_ofAt {U V : List (Fin D.p)} {Y : AtomWord laws D} {f : R.OMap (D.wd U) (D.wd V)}
    (hf : D.At f) (h : Y = (⟨U⟩ : AtomWord laws D)) :
    eqToHom h ≫ ofAt f hf =
      ofAt (ocast R (congrArg (fun X : AtomWord laws D => D.wd X.word) h.symm) rfl f) (at_ocast_src h hf) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  rfl

/-- **The half-braidings are compatible with the tensor product of words.** -/
theorem hb_tensor (a : Fin D.p) (Y Y' : AtomWord laws D) :
    hb a (Y ⊗ Y') = (α_ _ _ _).inv ≫ hb a Y ▷ Y' ≫ (α_ _ _ _).hom ≫ Y ◁ hb a Y' ≫ (α_ _ _ _).inv := by
  obtain ⟨U⟩ := Y
  obtain ⟨V⟩ := Y'
  have h0 : (α_ (letter a) (⟨U⟩ : AtomWord laws D) ⟨V⟩).inv = 𝟙 _ := rfl
  have hw1 : hb a (⟨U⟩ : AtomWord laws D) ▷ (⟨V⟩ : AtomWord laws D) =
      ofAt (tens (D.hbMap a U) (D.idm V)) (at_tens (at_hbMap a U) (D.at_idm V)) :=
    hom_ext (rd_tensor (at_hbMap a U) (D.at_idm V)).symm
  have hw2 : (⟨U⟩ : AtomWord laws D) ◁ hb a (⟨V⟩ : AtomWord laws D) =
      ofAt (tens (D.idm U) (D.hbMap a V)) (at_tens (D.at_idm U) (at_hbMap a V)) :=
    hom_ext (rd_tensor (D.at_idm U) (at_hbMap a V)).symm
  rw [h0, Category.id_comp, hw1, hw2, associator_hom', associator_inv', ofAt_comp_eqToHom, eqToHom_comp_ofAt,
    ← ofAt_comp]
  refine ofAt_congr ?_ _ _
  show D.hbMap a (U ++ V) = _
  rw [hbMap_append, ocast_ocast]

/-- The half-braiding of `a` past the letter `c` is the symmetry of `a` and `c`. -/
theorem hb_letter (a c : Fin D.p) : hb a (letter c) = sym a c :=
  ofAt_congr (hbMap_single a c) _ _

/-- The symmetries of `a, c` and `c, a` are mutually inverse. -/
theorem sym_inv (a c : Fin D.p) : sym a c ≫ sym c a = 𝟙 _ := by
  have h := ofAt_comp (D := D) (U := [a, c]) (V := [c, a]) (X := [a, c]) (at_symMap a c) (at_symMap c a)
  exact h.symm.trans ((ofAt_congr (symMap_inv a c) _ _).trans (ofAt_idm [a, c]))

/-- The half-braiding of a letter past a word is unitary. -/
theorem hb_unitary (a : Fin D.p) (Y : AtomWord laws D) :
    monoidalDagger.adjoint (hb a Y) ≫ hb a Y = 𝟙 _ ∧ hb a Y ≫ monoidalDagger.adjoint (hb a Y) = 𝟙 _ := by
  constructor
  · change dagger.adjoint (hb a Y) ≫ hb a Y = 𝟙 _
    rw [hb, adjoint_ofAt, ← ofAt_comp]
    exact (ofAt_congr (hbMap_unitary a Y.word).2 _ _).trans (ofAt_idm _)
  · change hb a Y ≫ dagger.adjoint (hb a Y) = 𝟙 _
    rw [hb, adjoint_ofAt, ← ofAt_comp]
    exact (ofAt_congr (hbMap_unitary a Y.word).1 _ _).trans (ofAt_idm _)

/-- **The letters of the neutral category at an atom are central symmetric letters** (Lemma 15.17 and Section 43). -/
def centralLetters : Decision.Spaces.Sharp.CentralLetters (fun a : Fin D.p => letter (D := D) a)
    (monoidalDagger (D := D)) where
  hb := hb
  natural := hb_natural
  tensor := hb_tensor
  unit := hb_unit
  unitary a Y := (hb_unitary a Y).1
  unitary' a Y := (hb_unitary a Y).2
  symm a b := by rw [hb_letter, hb_letter]; exact sym_inv a b

end AtomWord

end SymPlGH.Evaluation.Odd.Record
