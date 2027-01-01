module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorLaws
public import SymPlGH.Evaluation.Odd.Record.Whole.WholePasses

/-!
# The passage of the whole types through the action of the whole letter

Lemma 15.17 (the passage of a word through a word is the cable of the passages
through its letters), Lemma 15.16 (the passages of the whole lifts, the block `j` first; the passages are passed
by the crossings).

* The passage of a whole type through a physical word is, on the opened words, the two-block passage of the cut cables
  of its vacuum, cut by its incidence (`wordRd_passPhys_whole`). So a whole type passes a map between physical words
  as soon as every vacuum passes it (`passesMap_of_vacua`).
* Every vacuum passes the two exterior actions (from their squares), the passages of the vacua through the letters
  (the braid relation) and the block cuts (`vpasses_lact`, `vpasses_ract`, `vpasses_pass`, `vpasses_Q`), so every
  whole type passes the action of the whole letter (`passesMap_act`, with the closure of `WholeLifts.PassesMap` under
  composition, tensor products, casts, scalars and the cut by an incidence).
* For a map absorbing the range projection of a whole type, passing a whole type is the action square with the
  crossing (`WholeLifts.act_pass_of_passesMap`); the actions of the whole letters satisfy the laws of local actions
  (`ExteriorActions.toLocalActions_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (cutBy cutBy_comp cutBy_comp_left comp_cutBy cutBy_whiskerRight
  whiskerLeft_cutBy cutBy_cutBy cab twoCable whiskerRight_cab cab_whiskerLeft whiskerLeft_tensorHom_cab
  cab_tensorHom_whiskerRight whiskerRight_twoCable twoCable_natural)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ### Passing a whole type in the opened words -/

/-- The cut of a map on the right of a tensor product is the cut of the tensor product, when the cut commutes with
the target of the left map. -/
theorem cutBy_tensorHom_right' {z : 𝟙_ (WordCat laws) ⟶ 𝟙_ (WordCat laws)} {A B A' B' : WordCat laws}
    (hz : Chains.UnitCommutes z B) (f : A ⟶ B) (g : A' ⟶ B') : f ⊗ₘ cutBy z g = cutBy z (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, whiskerLeft_cutBy hz, comp_cutBy, ← MonoidalCategory.tensorHom_def]

/-- A map of the passing object after a cable enters its second passage, the passed objects written as one word. -/
theorem cab_whiskerLeft_word {H : WordCat laws} (u v : List (Fin R.letters)) (E : H ⟶ H)
    (f : H ⊗ (⟨u⟩ : WordCat laws) ⟶ (⟨u⟩ : WordCat laws) ⊗ H)
    (F : H ⊗ (⟨v⟩ : WordCat laws) ⟶ (⟨v⟩ : WordCat laws) ⊗ H) :
    cab f F ≫ ((⟨u ++ v⟩ : WordCat laws) ◁ E) = cab f (F ≫ ((⟨v⟩ : WordCat laws) ◁ E)) :=
  cab_whiskerLeft E f F

/-- Maps of the passed objects after a two-block passage enter its two passages. -/
theorem twoCable_whiskerLeft_out {X Y W : WordCat laws} (EX : X ⟶ X) (EY : Y ⟶ Y) (F : Y ⊗ W ⟶ W ⊗ Y)
    (G : X ⊗ W ⟶ W ⊗ X) : twoCable F G ≫ (W ◁ (EX ⊗ₘ EY)) = twoCable (F ≫ (W ◁ EY)) (G ≫ (W ◁ EX)) := by
  unfold twoCable
  calc _ = 𝟙 _ ⊗≫ (X ◁ F) ⊗≫ ((G ▷ Y) ≫ ((W ⊗ X) ◁ EY)) ⊗≫ ((W ◁ EX) ▷ Y) ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.tensorHom_def']
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ F) ⊗≫ (((X ⊗ W) ◁ EY) ≫ (G ▷ Y)) ⊗≫ ((W ◁ EX) ▷ Y) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by monoidal

namespace WholeLifts

variable {W : R.WholeLifts laws}

/-- **Passing a whole type survives a scalar.** -/
theorem passes_smul {t : W.T} {w w' : List (Fin R.letters)} {g : R.OMap w w'} (c : L.K) (h : W.PassesMap t g) :
    W.PassesMap t (c • g) := by
  unfold PassesMap at *
  rw [otensor_smul_right, ocomp_smul_right, h, otensor_smul_left, ocomp_smul_left]

/-- **Passing a whole type survives the cut by a central element acting equally on both sides of every word.** -/
theorem passes_ocut (hW : W.Laws) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hzw : ∀ w : List (Fin R.letters), Chains.UnitCommutes (wordCentral laws hz) (⟨w⟩ : WordCat laws)) {t : W.T}
    {w w' : List (Fin R.letters)} {g : R.OMap w w'} (hg : R.OBimod laws g) (h : W.PassesMap t g) :
    W.PassesMap t (ocut R z g) := by
  unfold PassesMap at *
  have hP := hW.obimod_proj t
  have hzg := obimod_ocut hz hg
  have h' := congrArg (wordRd laws) h
  rw [wordRd_ocomp laws (obimod_otensor hP hg) (obimod_passPhys hW t w'),
    wordRd_ocomp laws (obimod_passPhys hW t w) (obimod_otensor hg hP), wordRd_otensor laws hP hg,
    wordRd_otensor laws hg hP] at h'
  refine wordRd_injective laws (obimod_ocomp (obimod_passPhys hW t w') (obimod_otensor hP hzg))
    (obimod_ocomp (obimod_otensor hzg hP) (obimod_passPhys hW t w)) ?_
  rw [wordRd_ocomp laws (obimod_otensor hP hzg) (obimod_passPhys hW t w'),
    wordRd_ocomp laws (obimod_passPhys hW t w) (obimod_otensor hzg hP), wordRd_otensor laws hP hzg,
    wordRd_otensor laws hzg hP, wordRd_ocut laws hz hg, Chains.unitLeft_natural]
  change (wordRd laws (W.proj t) ⊗ₘ cutBy (wordCentral laws hz) (wordRd laws g)) ≫ _ =
    _ ≫ (cutBy (wordCentral laws hz) (wordRd laws g) ⊗ₘ wordRd laws (W.proj t))
  rw [cutBy_tensorHom_right' (hzw _), cutBy_comp_left, RecordVacua.ExteriorActions.cutBy_tensorHom_left', comp_cutBy,
    h']

/-- **For a map absorbing the range projection of a whole type, passing a whole type is the action square**: the
crossing with the whole type is the passage through its word followed by its range projection (Section 15). -/
theorem act_pass_of_passesMap (hW : W.Laws) {s : W.T} {c : Fin R.letters} {g : R.OMap (W.word s ++ [c]) [c]}
    (hgP : ocomp laws g (otensor laws (W.proj s) (oid laws [c])) = g) (t : W.T) (h : W.PassesMap t g) :
    ocomp laws (W.passPhys t [c]) (otensor laws (W.proj t) g) =
      ocomp laws (otensor laws g (W.proj t))
        (ocast R rfl (List.append_assoc _ _ _).symm
          (ocomp laws (otensor laws (oid laws (W.word s)) (W.passPhys t [c]))
            (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
              (otensor laws (W.cross t s) (oid laws [c]))))) := by
  have hPA := hW.obimod_proj s
  have hpc := obimod_passPhys hW t [c]
  have hQ : W.passPhys t (W.word s ++ [c]) = ocast R rfl (List.append_assoc _ _ _).symm
      (ocomp laws (otensor laws (oid laws (W.word s)) (W.passPhys t [c]))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.passPhys t (W.word s)) (oid laws [c])))) := by
    apply eq_of_heq
    exact (heq_passPhys_append hW t _ _).trans (heq_ocast _ _ _).symm
  have hC : ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _) (otensor laws (W.cross t s) (oid laws [c])) =
      ocomp laws (otensor laws (W.proj s) (oid laws (W.word t ++ [c])))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.passPhys t (W.word s)) (oid laws [c]))) := by
    apply eq_of_heq
    refine (heq_ocast _ _ _).trans ?_
    rw [cross_eq_pass' hW, otensor_ocomp_oid _ _ _ (obimod_passPhys hW t _)]
    refine heq_ocomp (List.append_assoc _ _ _) (List.append_assoc _ _ _) (List.append_assoc _ _ _) ?_
      (heq_ocast _ _ _).symm
    refine (heq_otensor_assoc _ _ _).trans ?_
    rw [otensor_oid_oid]
  have hI : ocomp laws (otensor laws (oid laws (W.word s)) (W.passPhys t [c]))
      (otensor laws (W.proj s) (oid laws (W.word t ++ [c]))) =
      ocomp laws (otensor laws (W.proj s) (oid laws ([c] ++ W.word t)))
        (otensor laws (oid laws (W.word s)) (W.passPhys t [c])) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hPA hpc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
      (obimod_oid laws _), ocomp_oid_left laws _ hPA.1, ocomp_oid_right, ocomp_oid_right,
      ocomp_oid_left laws _ hpc.1]
  have hX : ocast R (List.append_assoc (W.word s) [c] (W.word t)).symm
      (List.append_assoc (W.word s) [c] (W.word t)).symm
      (otensor laws (W.proj s) (oid laws ([c] ++ W.word t))) =
      otensor laws (otensor laws (W.proj s) (oid laws [c])) (oid laws (W.word t)) :=
    eq_of_heq ((heq_ocast _ _ _).trans ((heq_otensor rfl rfl rfl rfl HEq.rfl (heq_oid_append _ _)).trans
      (heq_otensor_assoc _ _ _).symm))
  unfold PassesMap at h
  rw [h]
  symm
  rw [hC, hQ, ocomp_assoc laws (otensor laws (oid laws (W.word s)) (W.passPhys t [c])), hI,
    ← ocomp_assoc laws (otensor laws (W.proj s) (oid laws ([c] ++ W.word t))),
    ocast_ocomp laws rfl (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm, ocomp_assoc, hX,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hPA (obimod_oid laws _)) (hW.obimod_proj t), hgP,
    ocomp_oid_right]

end WholeLifts

namespace RecordVacua

variable {X : RecordVacua laws}

/-! ### The passages of the whole types of realized vacua on the opened words -/

/-- **The passage of a whole type through a physical word** (Lemmas 15.16 and 15.17): the two-block passage of the
cables of its vacuum cut by its two blocks (the block `j` first), cut by its incidence. -/
theorem wordRd_passPhys_whole (hX : X.RecordLaws) (t : X.WT) (x : List (Fin R.letters)) :
    wordRd laws (X.wholeLifts.passPhys t x) = cutBy (wordCentral laws (X.z_central t.1 t.2.2.2))
      (twoCable ((X.rQ t.1 t.2.2.1 ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws (X.rE t.1) (fun c => X.rP t.1 c) x)
        ((X.rQ t.1 t.2.1 ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws (X.rE t.1) (fun c => X.rP t.1 c) x)) := by
  have hY := vacuaOfLaws_laws hX
  rw [X.passPhys_eq t x, wordRd_letterCable laws (X.obimod_projR t) (X.obimod_passR t) x]
  simp only [wordRd_projR, wordRd_passR]
  rw [wcable_cutBy (X.zW_idem _ _) (X.zW_comm _ _), wcable_twoCable]
  simp only [wordRd_bpassR]
  rw [wcable_restrict (wQ_e hY _ _) (wQ_idem hY _ _) (fun c => wp_cut hY _ _ c),
    wcable_restrict (wQ_e hY _ _) (wQ_idem hY _ _) (fun c => wp_cut hY _ _ c)]

/-- **A whole type passes a map between physical words when every vacuum passes it** (Lemma 15.16, cabled). -/
theorem passesMap_of_vacua (hX : X.RecordLaws) {x y : List (Fin R.letters)} {g : R.OMap x y} (hg : R.OBimod laws g)
    (h : ∀ w, (X.rE w ⊗ₘ wordRd laws g) ≫ wcable laws (X.rE w) (fun c => X.rP w c) y =
      wcable laws (X.rE w) (fun c => X.rP w c) x ≫ (wordRd laws g ⊗ₘ X.rE w)) (t : X.WT) :
    X.wholeLifts.PassesMap t g := by
  have hY := vacuaOfLaws_laws hX
  have hzz := X.zW_idem t.1 t.2.2.2
  have hPP : ∀ u, R.OBimod laws (X.wholeLifts.passPhys t u) := fun u => by
    rw [X.passPhys_eq t u]
    exact obimod_letterCable laws (X.obimod_projR t) (X.obimod_passR t) u
  have hP := X.obimod_projR t
  unfold WholeLifts.PassesMap
  refine wordRd_injective laws (obimod_ocomp (hPP y) (obimod_otensor hP hg))
    (obimod_ocomp (obimod_otensor hg hP) (hPP x)) ?_
  rw [wordRd_ocomp laws (obimod_otensor hP hg) (hPP y), wordRd_ocomp laws (hPP x) (obimod_otensor hg hP),
    wordRd_otensor laws hP hg, wordRd_otensor laws hg hP, wordRd_passPhys_whole hX, wordRd_passPhys_whole hX]
  change (wordRd laws (X.projR t) ⊗ₘ _) ≫ _ = _ ≫ (_ ⊗ₘ wordRd laws (X.projR t))
  rw [wordRd_projR, ExteriorActions.cutBy_tensorHom_left', cutBy_comp hzz, cutBy_comp_left,
    cutBy_tensorHom_right' (X.zW_comm _ _ _), comp_cutBy, cutBy_cutBy hzz]
  congr 1
  -- each block passes the map
  have hF : ∀ k : X.ι t.1, (X.rH t.1 ◁ wordRd laws g) ≫ ((X.rQ t.1 k ▷ (⟨y⟩ : WordCat laws)) ≫
      wcable laws (X.rE t.1) (fun c => X.rP t.1 c) y) = ((X.rQ t.1 k ▷ (⟨x⟩ : WordCat laws)) ≫
        wcable laws (X.rE t.1) (fun c => X.rP t.1 c) x) ≫ (wordRd laws g ▷ X.rH t.1) := by
    intro k
    have hQe : X.rQ t.1 k ≫ X.rE t.1 = X.rQ t.1 k := wQ_e hY t.1 k
    calc (X.rH t.1 ◁ wordRd laws g) ≫ ((X.rQ t.1 k ▷ (⟨y⟩ : WordCat laws)) ≫
          wcable laws (X.rE t.1) (fun c => X.rP t.1 c) y)
        = (X.rQ t.1 k ▷ (⟨x⟩ : WordCat laws)) ≫ (X.rE t.1 ▷ (⟨x⟩ : WordCat laws)) ≫
          (X.rH t.1 ◁ wordRd laws g) ≫ wcable laws (X.rE t.1) (fun c => X.rP t.1 c) y := by
          rw [whisker_exchange_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hQe]
      _ = (X.rQ t.1 k ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws (X.rE t.1) (fun c => X.rP t.1 c) x ≫
          (wordRd laws g ⊗ₘ X.rE t.1) := by
          rw [← MonoidalCategory.tensorHom_def_assoc, h t.1]
      _ = _ := by
          rw [MonoidalCategory.tensorHom_def', ← Category.assoc (wcable laws _ _ x), vcab_supp_right hY,
            Category.assoc]
  -- the block cuts pass through the two-block passage
  have hcut : ∀ k : X.ι t.1, (X.rQ t.1 k ▷ (⟨x⟩ : WordCat laws)) ≫ ((X.rQ t.1 k ▷ (⟨x⟩ : WordCat laws)) ≫
      wcable laws (X.rE t.1) (fun c => X.rP t.1 c) x) =
      (X.rQ t.1 k ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws (X.rE t.1) (fun c => X.rP t.1 c) x := by
    intro k
    rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, wQ_idem hY]
  have hcut' : ∀ k : X.ι t.1, ((X.rQ t.1 k ▷ (⟨x⟩ : WordCat laws)) ≫
      wcable laws (X.rE t.1) (fun c => X.rP t.1 c) x) ≫ ((⟨x⟩ : WordCat laws) ◁ X.rQ t.1 k) =
      (X.rQ t.1 k ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws (X.rE t.1) (fun c => X.rP t.1 c) x := by
    intro k
    rw [Category.assoc, ← vcab_comm_left hY, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, wQ_idem hY]
  change ((X.rQ t.1 t.2.1 ⊗ₘ X.rQ t.1 t.2.2.1) ⊗ₘ wordRd laws g) ≫ _ =
    _ ≫ (wordRd laws g ⊗ₘ (X.rQ t.1 t.2.1 ⊗ₘ X.rQ t.1 t.2.2.1))
  rw [MonoidalCategory.tensorHom_def, Category.assoc, twoCable_natural _ (hF _) (hF _), ← Category.assoc,
    whiskerRight_twoCable, hcut, hcut, MonoidalCategory.tensorHom_def', ← Category.assoc,
    twoCable_whiskerLeft_out, hcut', hcut']

namespace ExteriorActions

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {E : X.ExteriorActions rd}

section Vacua

variable (hX : X.RecordLaws) (hE : E.Laws) (a : Fin p)
include hX hE

/-- The left action absorbs the projection of its vacuum. -/
theorem rL_e : (X.rE (E.ty a).1 ▷ (⟨[base a]⟩ : WordCat laws)) ≫ E.rL a = E.rL a := by
  rw [← rL_cut hX hE a, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, e_wQ (vacuaOfLaws_laws hX)]

/-- The right action absorbs the projection of its vacuum. -/
theorem rR_e : ((⟨[base a]⟩ : WordCat laws) ◁ X.rE (E.ty a).1) ≫ E.rR a = E.rR a := by
  rw [← rR_cut hX hE a, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e_wQ (vacuaOfLaws_laws hX)]

omit hE in
/-- The passage of a vacuum through a letter is its cable through the letter. -/
theorem wcable_one_letter (w : X.V) (c : Fin R.letters) :
    wcable laws (X.rE w) (fun c => X.rP w c) [c] = X.rP w c := by
  have hY := vacuaOfLaws_laws hX
  refine wcable_single c ?_
  have h := hX.pass_supp c w
  rw [← h, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, we_idem hY]

omit hE in
/-- The passage of a vacuum through a letter absorbs its projection on the output. -/
theorem rP_e (w : X.V) (c : Fin R.letters) :
    X.rP w c ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rE w) = X.rP w c := by
  have hY := vacuaOfLaws_laws hX
  rw [← hX.pass_supp c w, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, we_idem hY]

/-- **Every vacuum passes the left action** (Lemma 15.17, the square of the left action, uncompressed). -/
theorem vpasses_lact (w : X.V) : (X.rE w ⊗ₘ E.rL a) ≫ wcable laws (X.rE w) (fun c => X.rP w c) [base a] =
    wcable laws (X.rE w) (fun c => X.rP w c) (X.host (E.ty a).1 ++ [base a]) ≫ (E.rL a ⊗ₘ X.rE w) := by
  have hY := vacuaOfLaws_laws hX
  have hsq : (X.rH w ◁ E.rL a) ≫ X.rP w (base a) =
      cab (wcable laws (X.rE w) (fun c => X.rP w c) (X.host (E.ty a).1)) (X.rP w (base a)) ≫
        (E.rL a ▷ X.rH w) := by
    rw [hE.pass_lact a w, show X.rX w (E.ty a).1 = _ from wordRd_vcross' hY w (E.ty a).1,
      vcab_comm_e hY w (E.ty a).1]
    have e1 : cab (wcable laws (X.rE w) (fun c => X.rP w c) (X.host (E.ty a).1) ≫ (X.rE (E.ty a).1 ▷ X.rH w))
        (X.rP w (base a)) = cab (wcable laws (X.rE w) (fun c => X.rP w c) (X.host (E.ty a).1)) (X.rP w (base a)) ≫
          ((X.rE (E.ty a).1 ⊗ₘ 𝟙 (⟨[base a]⟩ : WordCat laws)) ▷ X.rH w) := by
      rw [cab_tensorHom_whiskerRight, MonoidalCategory.id_whiskerRight, Category.comp_id]
    calc _ = cab (wcable laws (X.rE w) (fun c => X.rP w c) (X.host (E.ty a).1) ≫ (X.rE (E.ty a).1 ▷ X.rH w))
          (X.rP w (base a)) ≫ (E.rL a ▷ X.rH w) := by
          unfold cab
          simp only [Category.assoc]
      _ = _ := by
          rw [e1, Category.assoc, ← MonoidalCategory.comp_whiskerRight, MonoidalCategory.tensorHom_id, rL_e hX hE a]
  rw [wcable_one_letter hX w, wcable_append (we_idem hY w) (fun c => wp_supp hY w c), wcable_one_letter hX w]
  calc (X.rE w ⊗ₘ E.rL a) ≫ X.rP w (base a) = (X.rE w ▷ _) ≫ ((X.rH w ◁ E.rL a) ≫ X.rP w (base a)) := by
        rw [MonoidalCategory.tensorHom_def, Category.assoc]
    _ = cab (wcable laws (X.rE w) (fun c => X.rP w c) (X.host (E.ty a).1)) (X.rP w (base a)) ≫
          (E.rL a ▷ X.rH w) := by
        rw [hsq, ← Category.assoc, whiskerRight_cab, vcab_supp_left hY]
    _ = cab (wcable laws (X.rE w) (fun c => X.rP w c) (X.host (E.ty a).1)) (X.rP w (base a)) ≫
          (E.rL a ⊗ₘ X.rE w) := by
        rw [MonoidalCategory.tensorHom_def, ← whisker_exchange, ← Category.assoc, cab_whiskerLeft, rP_e hX]

/-- **Every vacuum passes the right action** (Lemma 15.17, the square of the right action, uncompressed). -/
theorem vpasses_ract (w : X.V) : (X.rE w ⊗ₘ E.rR a) ≫ wcable laws (X.rE w) (fun c => X.rP w c) [base a] =
    wcable laws (X.rE w) (fun c => X.rP w c) ([base a] ++ X.host (E.ty a).1) ≫ (E.rR a ⊗ₘ X.rE w) := by
  have hY := vacuaOfLaws_laws hX
  have hsq : (X.rH w ◁ E.rR a) ≫ X.rP w (base a) =
      cab (X.rP w (base a)) (wcable laws (X.rE w) (fun c => X.rP w c) (X.host (E.ty a).1)) ≫
        (E.rR a ▷ X.rH w) := by
    rw [hE.pass_ract a w, show X.rX w (E.ty a).1 = _ from wordRd_vcross' hY w (E.ty a).1,
      vcab_comm_e hY w (E.ty a).1]
    have e1 : cab (X.rP w (base a))
        (wcable laws (X.rE w) (fun c => X.rP w c) (X.host (E.ty a).1) ≫ (X.rE (E.ty a).1 ▷ X.rH w)) =
        cab (X.rP w (base a)) (wcable laws (X.rE w) (fun c => X.rP w c) (X.host (E.ty a).1)) ≫
          ((𝟙 (⟨[base a]⟩ : WordCat laws) ⊗ₘ X.rE (E.ty a).1) ▷ X.rH w) := by
      rw [cab_tensorHom_whiskerRight, MonoidalCategory.id_whiskerRight, Category.comp_id]
    calc _ = cab (X.rP w (base a))
          (wcable laws (X.rE w) (fun c => X.rP w c) (X.host (E.ty a).1) ≫ (X.rE (E.ty a).1 ▷ X.rH w)) ≫
            (E.rR a ▷ X.rH w) := by
          unfold cab
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = _ := by
          rw [e1, Category.assoc, ← MonoidalCategory.comp_whiskerRight, MonoidalCategory.id_tensorHom, rR_e hX hE a]
  rw [wcable_one_letter hX w]
  change _ = cab (X.rP w (base a)) (wcable laws (X.rE w) (fun c => X.rP w c) (X.host (E.ty a).1)) ≫ _
  calc (X.rE w ⊗ₘ E.rR a) ≫ X.rP w (base a) = (X.rE w ▷ _) ≫ ((X.rH w ◁ E.rR a) ≫ X.rP w (base a)) := by
        rw [MonoidalCategory.tensorHom_def, Category.assoc]
    _ = cab (X.rP w (base a)) (wcable laws (X.rE w) (fun c => X.rP w c) (X.host (E.ty a).1)) ≫
          (E.rR a ▷ X.rH w) := by
        rw [hsq, ← Category.assoc, whiskerRight_cab, wp_supp hY]
    _ = cab (X.rP w (base a)) (wcable laws (X.rE w) (fun c => X.rP w c) (X.host (E.ty a).1)) ≫
          (E.rR a ⊗ₘ X.rE w) := by
        rw [MonoidalCategory.tensorHom_def, ← whisker_exchange, ← Category.assoc, cab_whiskerLeft, vcab_supp_right hY]

omit hE in
/-- **Every vacuum passes the passage of a vacuum through a letter** (Lemma 15.16: the braid relation). -/
theorem vpasses_pass (w v : X.V) (c : Fin R.letters) :
    (X.rE w ⊗ₘ X.rP v c) ≫ wcable laws (X.rE w) (fun c => X.rP w c) ([c] ++ X.host v) =
      wcable laws (X.rE w) (fun c => X.rP w c) (X.host v ++ [c]) ≫ (X.rP v c ⊗ₘ X.rE w) := by
  have hY := vacuaOfLaws_laws hX
  have hb := hX.pass_braid c w v
  rw [show X.rX w v = _ from wordRd_vcross' hY w v] at hb
  -- the braid relation as a relation of cables
  have hcab : cab ((X.rH w ◁ X.rE v) ≫ wcable laws (X.rE w) (fun c => X.rP w c) (X.host v)) (X.rP w c) ≫
      (X.rP v c ▷ X.rH w) = (X.rH w ◁ X.rP v c) ≫
        cab (X.rP w c) ((X.rH w ◁ X.rE v) ≫ wcable laws (X.rE w) (fun c => X.rP w c) (X.host v)) := by
    unfold cab
    have := congrArg (fun f => (α_ _ _ _).inv ≫ f ≫ (α_ _ _ _).inv) hb
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at this
    simpa only [Category.assoc] using this
  have hK1 : cab ((X.rH w ◁ X.rE v) ≫ wcable laws (X.rE w) (fun c => X.rP w c) (X.host v)) (X.rP w c) =
      cab (wcable laws (X.rE w) (fun c => X.rP w c) (X.host v)) (X.rP w c) ≫
        ((X.rE v ⊗ₘ 𝟙 (⟨[c]⟩ : WordCat laws)) ▷ X.rH w) := by
    rw [vcab_comm_e hY w v, cab_tensorHom_whiskerRight, MonoidalCategory.id_whiskerRight, Category.comp_id]
  have hK2 : (X.rH w ◁ X.rP v c) ≫
      cab (X.rP w c) ((X.rH w ◁ X.rE v) ≫ wcable laws (X.rE w) (fun c => X.rP w c) (X.host v)) =
      (X.rH w ◁ X.rP v c) ≫ cab (X.rP w c) (wcable laws (X.rE w) (fun c => X.rP w c) (X.host v)) := by
    have e : cab (X.rP w c) ((X.rH w ◁ X.rE v) ≫ wcable laws (X.rE w) (fun c => X.rP w c) (X.host v)) =
        (X.rH w ◁ (𝟙 (⟨[c]⟩ : WordCat laws) ⊗ₘ X.rE v)) ≫
          cab (X.rP w c) (wcable laws (X.rE w) (fun c => X.rP w c) (X.host v)) := by
      rw [whiskerLeft_tensorHom_cab, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [e, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, MonoidalCategory.id_tensorHom, rP_e hX]
  rw [wcable_append (we_idem hY w) (fun c => wp_supp hY w c) [c] (X.host v),
    wcable_append (we_idem hY w) (fun c => wp_supp hY w c) (X.host v) [c], wcable_one_letter hX w]
  calc (X.rE w ⊗ₘ X.rP v c) ≫ cab (X.rP w c) (wcable laws (X.rE w) (fun c => X.rP w c) (X.host v))
      = (X.rE w ▷ _) ≫ ((X.rH w ◁ X.rP v c) ≫
          cab (X.rP w c) (wcable laws (X.rE w) (fun c => X.rP w c) (X.host v))) := by
        rw [MonoidalCategory.tensorHom_def, Category.assoc]
    _ = cab (wcable laws (X.rE w) (fun c => X.rP w c) (X.host v)) (X.rP w c) ≫ (X.rP v c ▷ X.rH w) := by
        rw [← hK2, ← hcab, hK1, Category.assoc, ← MonoidalCategory.comp_whiskerRight, MonoidalCategory.tensorHom_id,
          wp_supp hY, ← Category.assoc, whiskerRight_cab, vcab_supp_left hY]
    _ = _ := by
        rw [MonoidalCategory.tensorHom_def', ← Category.assoc, cab_whiskerLeft_word, rP_e hX]

omit hE in
/-- **Every vacuum passes the block cuts of every vacuum** (Lemma 15.16: the crossings carry the block cuts). -/
theorem vpasses_Q (w v : X.V) (k : X.ι v) :
    (X.rE w ⊗ₘ X.rQ v k) ≫ wcable laws (X.rE w) (fun c => X.rP w c) (X.host v) =
      wcable laws (X.rE w) (fun c => X.rP w c) (X.host v) ≫ (X.rQ v k ⊗ₘ X.rE w) := by
  have hY := vacuaOfLaws_laws hX
  rw [MonoidalCategory.tensorHom_def, Category.assoc, vcab_comm_right hY, ← Category.assoc, vcab_supp_left hY,
    MonoidalCategory.tensorHom_def', ← Category.assoc, vcab_supp_right hY]

end Vacua

section Passes

variable (hX : X.RecordLaws) (hcc : X.CupCap) (hE : E.Laws) (a : Fin p)

include hX hcc in
/-- **Every whole type passes the passage of a block through a letter.** -/
theorem passesMap_bpassR (v : X.V) (k : X.ι v) (c : Fin R.letters) (t : X.WT) :
    X.wholeLifts.PassesMap t (X.bpassR v k c) := by
  have hW := wholeLifts_laws_of hX hcc
  have hQ : X.wholeLifts.PassesMap t (X.Q v k) := passesMap_of_vacua hX (X.obimod_Q v k) (vpasses_Q hX · v k) t
  have hp : X.wholeLifts.PassesMap t (X.pass v c) :=
    passesMap_of_vacua hX (X.obimod_pass v c) (vpasses_pass hX · v c) t
  unfold bpassR
  exact WholeLifts.passes_ocomp hW (obimod_otensor (obimod_oid laws _) (X.obimod_Q v k))
    (obimod_ocomp (X.obimod_pass v c) (obimod_otensor (X.obimod_Q v k) (obimod_oid laws _)))
    (WholeLifts.passes_otensor hW (obimod_oid laws _) (X.obimod_Q v k) (WholeLifts.passes_oid hW t _) hQ)
    (WholeLifts.passes_ocomp hW (X.obimod_pass v c) (obimod_otensor (X.obimod_Q v k) (obimod_oid laws _)) hp
      (WholeLifts.passes_otensor hW (X.obimod_Q v k) (obimod_oid laws _) hQ (WholeLifts.passes_oid hW t _)))

include hX hcc hE in
/-- **Every whole type passes the action of the whole letter of a piece** (Lemma 15.17). -/
theorem passesMap_act (t : X.WT) : X.wholeLifts.PassesMap t (E.act a) := by
  have hW := wholeLifts_laws_of hX hcc
  have hL : X.wholeLifts.PassesMap t (E.lact a) :=
    passesMap_of_vacua hX (hE.obimod_lact a) (vpasses_lact hX hE a) t
  have hR : X.wholeLifts.PassesMap t (E.ract a) :=
    passesMap_of_vacua hX (hE.obimod_ract a) (vpasses_ract hX hE a) t
  have hT : X.wholeLifts.PassesMap t (E.tact a) :=
    WholeLifts.passes_ocomp hW (hE.obimod_ract a) (X.obimod_bpassR _ _ _) hR (passesMap_bpassR hX hcc _ _ _ t)
  have hin := obimod_ocomp (hE.obimod_lact a) (obimod_ocast (List.append_assoc _ _ _).symm rfl
    (obimod_otensor (obimod_oid laws (X.host (E.ty a).1)) (obimod_tact hE a)))
  exact WholeLifts.passes_ocut hW (X.z_central _ _) (X.zW_comm _ _) (obimod_smul _ hin)
    (WholeLifts.passes_smul _ (WholeLifts.passes_ocomp hW (hE.obimod_lact a)
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_tact hE a))) hL
      (WholeLifts.passes_ocast _ _ (WholeLifts.passes_otensor hW (obimod_oid laws _) (obimod_tact hE a)
        (WholeLifts.passes_oid hW t _) hT))))

end Passes

/-! ### The laws of the local actions -/

/-- **The actions of the whole letters through the two exterior actions satisfy the laws of local actions**
(Lemmas 15.16 and 15.17): they land in the readers, absorb the range projections and the readers on their
sources, are modules for the products and the units of the whole types, and every whole type passes them. -/
theorem toLocalActions_laws (hX : X.RecordLaws) (hcc : X.CupCap) (hrd : X.Readers rd)
    (hrdb : ∀ a, R.OBimod laws (rd a)) (hE : E.Laws) : E.toLocalActions.Laws where
  obimod_act := obimod_act hE
  reader_act a := reader_act hE a hrdb
  act_reader := act_reader hX hE hrd hrdb
  act_mul := act_mul hX hE hrd hrdb
  act_unit := act_unit hX hE hrdb
  act_pass a t := by
    have hW := wholeLifts_laws_of hX hcc
    have hgP : ocomp laws (E.act a) (otensor laws (X.wholeLifts.proj (E.ty a)) (oid laws [base a])) = E.act a := by
      conv_lhs => rw [← act_reader hX hE hrd hrdb a]
      rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_proj _) (hrdb a), hW.proj_idem,
        ocomp_oid_right, act_reader hX hE hrd hrdb a]
    exact WholeLifts.act_pass_of_passesMap hW hgP t (passesMap_act hX hcc hE a t)

end ExteriorActions

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
