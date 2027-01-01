module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftPass
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftTransfer

/-!
# The passages of the whole lifts through the ambient words of other whole types

Lemma 15.17 (the passage of a word through a word, by cabling), Lemma 15.16 (the
passages of the whole lifts are natural for the products and units of the passed lifts).

For realized vacua at a component with their laws in the corner:

* `blockReads`: the record maps of a whole type read as its whole lift at the standard scaling (`BlockReads`);
* the passage of a whole type through a word is unitary on the range of the type; by positivity of the opened words
  it commutes with the range projection of a passed whole type (`passPhys_natural_proj`);
* a product or a unit of a type natural for its passages through the letters is natural for its cable through a word
  (`wcable_mul`, `wcable_unit`); with the crossings inverse to each other, the passage of a type through the ambient
  word of another is natural for the product and the unit of the other (`passPhys_natural_mul`,
  `passPhys_natural_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Structure (RangeCentre RangeVacua RangeBlockAt RangeBlock cutBy cab twoCable
  cutBy_comp cutBy_whiskerRight whiskerLeft_cutBy adjoint_cutBy twoCable_cutBy cutBy_smul)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws}

/-- The word reading of the physical passage of a type is the word cable of the passages. -/
theorem wordRd_passPhys (t : X.WT) (x : List (Fin R.letters)) :
    wordRd laws (X.wholeLifts.passPhys t x) =
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) x := by
  rw [passPhys_eq, wordRd_letterCable laws (X.obimod_projR t) (X.obimod_passR t)]

/-- The physical passage of a type of the whole lifts is a bimodule map. -/
theorem obimod_passPhysW (t : X.WT) (x : List (Fin R.letters)) : R.OBimod laws (X.wholeLifts.passPhys t x) := by
  rw [passPhys_eq]
  exact obimod_letterCable laws (X.obimod_projR t) (X.obimod_passR t) x

/-- The product of the whole lifts is a bimodule map. -/
theorem obimod_mulW (t : X.WT) : R.OBimod laws (X.wholeLifts.mul t) :=
  obimod_ocut (X.z_central _ _) (obimod_smul _ (X.obimod_wmulR _ _ _))

/-- The unit of the whole lifts is a bimodule map. -/
theorem obimod_unitW (t : X.WT) : R.OBimod laws (X.wholeLifts.unit t) :=
  obimod_ocut (X.z_central _ _) (obimod_smul _ (X.obimod_wunitR _ _ _))

/-- The crossing of the whole lifts is a bimodule map. -/
theorem obimod_crossW (t t' : X.WT) : R.OBimod laws (X.wholeLifts.cross t t') :=
  obimod_ocomp (obimod_otensor (X.obimod_projR t') (X.obimod_projR t))
    (obimod_ocomp (obimod_letterCable laws (X.obimod_projR t) (X.obimod_passR t) _)
      (obimod_otensor (X.obimod_projR t) (X.obimod_projR t')))

variable {Y : X.Vacua} (hY : Y.Laws)
include hY

/-- The block size of every vacuum is positive. -/
theorem b_pos (v : X.V) : 0 < X.b v := by
  have h := (Y.vac v).dB_pos
  rw [Y.dB_eq] at h
  exact_mod_cast h

/-- **The record maps of a whole type read as its whole lift at the standard scaling** (Lemma 15.17). -/
theorem blockReads (t : X.WT) : BlockReads (wholeAt hY t) (X.b t.1) (X.sqrtb t.1) (X.projR t)
    (X.wholeLifts.mul t) (X.wholeLifts.unit t) (X.wholeLifts.cross t t) where
  obimod_P := X.obimod_projR t
  obimod_M := X.obimod_mulW t
  obimod_U := X.obimod_unitW t
  obimod_S := X.obimod_crossW t t
  b_pos := b_pos hY t.1
  dB_eq := wholeAt_dB hY t
  s_eq := X.sqrtb_spec t.1
  read_P := (wholeAt_e hY t).symm
  read_M := by
    have hm := X.obimod_wmulR t.1 t.2.1 t.2.2.1
    rw [wholeAt_mul hY]
    show wordRd laws (ocut R (X.z t.1 t.2.2.2) (X.sqrtb t.1 • X.wmulR t.1 t.2.1 t.2.2.1)) = _
    rw [wordRd_ocut_eq (X.z_central _ _) (obimod_smul _ hm), wordRd_smul laws _ hm (obimod_smul _ hm), cutBy_smul,
      wordRd_ocut_eq (X.z_central _ _) hm]
  read_U := by
    have hu := X.obimod_wunitR t.1 t.2.1 t.2.2.1
    rw [wholeAt_unit hY]
    show wordRd laws (ocut R (X.z t.1 t.2.2.2) ((X.sqrtb t.1)⁻¹ • X.wunitR t.1 t.2.1 t.2.2.1)) = _
    rw [wordRd_ocut_eq (X.z_central _ _) (obimod_smul _ hu), wordRd_smul laws _ hu (obimod_smul _ hu), cutBy_smul,
      wordRd_ocut_eq (X.z_central _ _) hu, map_inv₀]
  read_S := wordRd_cross_self hY t

/-! ### Unitarity and supports of the passages -/

/-- The reading of the whole projection is self-adjoint. -/
theorem Pt_adj (t : X.WT) :
    (wordDagger laws).adjoint (wordRd laws (X.projR t)) = wordRd laws (X.projR t) := by
  have h := (wholeAt hY t).e_adj
  rwa [wholeAt_e] at h

/-- The reading of the whole passage is unitary on the projection. -/
theorem Pw_unitary (t : X.WT) (c : Fin R.letters) :
    wordRd laws (X.passR t c) ≫ (wordDagger laws).adjoint (wordRd laws (X.passR t c)) =
      wordRd laws (X.projR t) ▷ (⟨[c]⟩ : WordCat laws) := by
  rw [wordRd_passR', adjoint_cutBy (X.zW_adj _ _), cutBy_comp (X.zW_idem _ _), wpass_unitary_cut hY,
    wordRd_projR, MonoidalCategory.tensorHom_id, cutBy_whiskerRight]

/-- The adjoint reading of the whole passage is unitary on the projection. -/
theorem Pw_unitary' (t : X.WT) (c : Fin R.letters) :
    (wordDagger laws).adjoint (wordRd laws (X.passR t c)) ≫ wordRd laws (X.passR t c) =
      (⟨[c]⟩ : WordCat laws) ◁ wordRd laws (X.projR t) := by
  rw [wordRd_passR', adjoint_cutBy (X.zW_adj _ _), cutBy_comp (X.zW_idem _ _), wpass_unitary_cut' hY,
    wordRd_projR, MonoidalCategory.id_tensorHom, whiskerLeft_cutBy (X.zW_comm _ _ [c])]

/-- The whole passage absorbs the whole projection. -/
theorem Pw_supp (t : X.WT) (c : Fin R.letters) :
    (wordRd laws (X.projR t) ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (X.passR t c) = wordRd laws (X.passR t c) := by
  rw [wordRd_projR, wordRd_passR, cutBy_whiskerRight, cutBy_comp (X.zW_idem _ _),
    Structure.whiskerRight_twoCable, bp_absorb hY, bp_absorb hY]

/-- The whole cable is unitary on the projection. -/
theorem L_unitary (t : X.WT) (x : List (Fin R.letters)) :
    wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) x ≫
      (wordDagger laws).adjoint (wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) x) =
      wordRd laws (X.projR t) ▷ (⟨x⟩ : WordCat laws) :=
  wcable_unitary (Pt_idem hY t) (Pt_adj hY t) (Pw_unitary hY t) (Pw_unitary' hY t) (Pw_supp hY t) x

/-- The adjoint whole cable is unitary on the projection. -/
theorem L_unitary' (t : X.WT) (x : List (Fin R.letters)) :
    (wordDagger laws).adjoint (wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) x) ≫
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) x =
      (⟨x⟩ : WordCat laws) ◁ wordRd laws (X.projR t) :=
  wcable_unitary' (Pt_idem hY t) (Pt_adj hY t) (Pw_unitary' hY t) (Pw_supp hY t) x

/-- The whole cable absorbs the projection on the left. -/
theorem L_supp_left (t : X.WT) (x : List (Fin R.letters)) :
    (wordRd laws (X.projR t) ▷ (⟨x⟩ : WordCat laws)) ≫
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) x =
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) x :=
  wcable_supp (Pt_idem hY t) (Pw_supp hY t) x

/-- The whole cable absorbs the projection on the right. -/
theorem L_supp_right (t : X.WT) (x : List (Fin R.letters)) :
    wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) x ≫
      ((⟨x⟩ : WordCat laws) ◁ wordRd laws (X.projR t)) =
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) x := by
  rw [← L_unitary' hY, ← Category.assoc, L_unitary hY, L_supp_left hY]

/-! ### The crossings as compressed passages -/

/-- The crossing of two whole types is the passage of the first restricted to the range of the second. -/
theorem K_eq (t t' : X.WT) : wordRd laws (X.wholeLifts.cross t t') =
    ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws (X.projR t')) ≫
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1) ≫
        (wordRd laws (X.projR t') ▷ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)) := by
  have hc : wordRd laws (X.wholeLifts.cross t t') = (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1) ≫
        (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) := by
    change wordRd laws (ocomp laws (otensor laws (X.projR t') (X.projR t))
      (ocomp laws (letterCable laws (X.projR t) (X.passR t) (X.host t'.1 ++ X.host t'.1))
        (otensor laws (X.projR t) (X.projR t')))) = _
    rw [wordRd_ocomp laws (obimod_ocomp (obimod_letterCable laws (X.obimod_projR t) (X.obimod_passR t) _)
        (obimod_otensor (X.obimod_projR t) (X.obimod_projR t')))
        (obimod_otensor (X.obimod_projR t') (X.obimod_projR t)),
      wordRd_ocomp laws (obimod_otensor (X.obimod_projR t) (X.obimod_projR t'))
        (obimod_letterCable laws (X.obimod_projR t) (X.obimod_passR t) _),
      wordRd_otensor laws (X.obimod_projR t) (X.obimod_projR t'),
      wordRd_otensor laws (X.obimod_projR t') (X.obimod_projR t),
      wordRd_letterCable laws (X.obimod_projR t) (X.obimod_passR t), Category.assoc]
  rw [hc, MonoidalCategory.tensorHom_def' (wordRd laws (X.projR t)), Category.assoc,
    reassoc_of% (L_supp_left hY t _), MonoidalCategory.tensorHom_def' (wordRd laws (X.projR t')),
    reassoc_of% (L_supp_right hY t _)]

/-- The adjoint of a crossing map is the reversed crossing map. -/
theorem wcm_adj (t t' : X.WT) : (wordDagger laws).adjoint (wcm hY t t') = wcm hY t' t :=
  (Corner.und_adjoint _).symm.trans (congrArg Corner.und ((Vacua.rv hY).wholeCrossMap_adjoint _ _ _ _))

/-- The adjoint of the crossing of the whole lifts is the reversed crossing. -/
theorem wordRd_cross_adj (t t' : X.WT) :
    (wordDagger laws).adjoint (wordRd laws (X.wholeLifts.cross t t')) = wordRd laws (X.wholeLifts.cross t' t) := by
  rw [wordRd_cross hY, wordRd_cross hY, (wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_comp,
    Fine.adjoint_tensorHom', Fine.adjoint_tensorHom', Pt_adj hY, Pt_adj hY, wcm_adj hY, Category.assoc]

/-- **Positivity**: the passage of a whole type through the ambient word of another commutes with the range
projection of the other. -/
theorem passPhys_comm_proj (t t' : X.WT) :
    ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws (X.projR t')) ≫
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1) =
    wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1) ≫
      (wordRd laws (X.projR t') ▷ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)) := by
  have hK : wordRd laws (X.wholeLifts.cross t t') ≫ (wordDagger laws).adjoint (wordRd laws (X.wholeLifts.cross t t')) =
      wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t') := by
    rw [wordRd_cross_adj hY]
    exact wordRd_cross_inv hY t t'
  have hK' : (wordDagger laws).adjoint (wordRd laws (X.wholeLifts.cross t t')) ≫ wordRd laws (X.wholeLifts.cross t t') =
      wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t) := by
    rw [wordRd_cross_adj hY]
    exact wordRd_cross_inv hY t' t
  rw [K_eq hY] at hK hK'
  exact Structure.whiskerLeft_comp_eq_of_unitary (wordCat_eq_zero_of_comp_adjoint laws) (Pt_idem hY t')
    (Pt_adj hY t') (L_unitary hY t _) (L_unitary' hY t _) hK hK'

/-- **The passage of a whole type through the ambient word of another is natural for the range projection of the
other** (the law `pass_natural_proj`). -/
theorem passPhys_natural_proj (t t' : X.WT) :
    ocomp laws (X.wholeLifts.passPhys t (X.wholeLifts.word t'))
        (otensor laws (oid laws (X.wholeLifts.word t)) (X.wholeLifts.proj t')) =
      ocomp laws (otensor laws (X.wholeLifts.proj t') (oid laws (X.wholeLifts.word t)))
        (X.wholeLifts.passPhys t (X.wholeLifts.word t')) := by
  have hL := X.obimod_passPhysW t (X.wholeLifts.word t')
  have hQ := X.obimod_projR t'
  refine wordRd_injective laws (obimod_ocomp hL (obimod_otensor (obimod_oid laws _) hQ))
    (obimod_ocomp (obimod_otensor hQ (obimod_oid laws _)) hL) ?_
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hQ) hL,
    wordRd_ocomp laws hL (obimod_otensor hQ (obimod_oid laws _)), wordRd_otensor laws (obimod_oid laws _) hQ,
    wordRd_otensor laws hQ (obimod_oid laws _), wordRd_oid, wordRd_passPhys,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
  exact passPhys_comm_proj hY t t'

/-! ### The products and the units of the passed types -/

/-- The product of the whole lifts absorbs the projections on its target. -/
theorem Mw_proj (t : X.WT) : wordRd laws (X.wholeLifts.mul t) ≫ wordRd laws (X.projR t) =
    wordRd laws (X.wholeLifts.mul t) := by
  have h := congrArg (wordRd laws) (blockReads hY t).proj_mul
  rwa [wordRd_ocomp laws (X.obimod_mulW t) (X.obimod_projR t)] at h

/-- The product of the whole lifts absorbs the projections on its source. -/
theorem Mw_supp (t : X.WT) : (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t)) ≫ wordRd laws (X.wholeLifts.mul t) =
    wordRd laws (X.wholeLifts.mul t) := by
  have h := congrArg (wordRd laws) (blockReads hY t).mul_proj
  rwa [wordRd_ocomp laws (obimod_otensor (X.obimod_projR t) (X.obimod_projR t)) (X.obimod_mulW t),
    wordRd_otensor laws (X.obimod_projR t) (X.obimod_projR t)] at h

/-- The unit of the whole lifts absorbs the projection. -/
theorem Uw_proj (t : X.WT) : wordRd laws (X.wholeLifts.unit t) ≫ wordRd laws (X.projR t) =
    wordRd laws (X.wholeLifts.unit t) := by
  have h := congrArg (wordRd laws) (blockReads hY t).proj_unit
  rwa [wordRd_ocomp laws (X.obimod_unitW t) (X.obimod_projR t)] at h

/-- The crossing of two whole types is the passage of the first followed by the range projection of the second. -/
theorem K_eq_right (t t' : X.WT) : wordRd laws (X.wholeLifts.cross t t') =
    wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1) ≫
      (wordRd laws (X.projR t') ▷ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)) := by
  rw [K_eq hY, reassoc_of% (passPhys_comm_proj hY t t'), ← MonoidalCategory.comp_whiskerRight, Pt_idem hY]

/-- The crossing of two whole types is the range projection of the second followed by the passage of the first. -/
theorem K_eq_left (t t' : X.WT) : wordRd laws (X.wholeLifts.cross t t') =
    ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws (X.projR t')) ≫
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1) := by
  rw [K_eq_right hY, ← passPhys_comm_proj hY]

/-- The crossing of the whole lifts absorbs the projections on its target. -/
theorem K_out (t t' : X.WT) : wordRd laws (X.wholeLifts.cross t t') ≫
    (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) = wordRd laws (X.wholeLifts.cross t t') := by
  have h : ((wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫ wcm hY t t' ≫
      (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t))) ≫ (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) =
      (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫ wcm hY t t' ≫
        (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) := by
    rw [Category.assoc, Category.assoc, PP_idem hY]
  rw [wordRd_cross hY]
  exact h

/-- The crossing of the whole lifts absorbs the projections on its source. -/
theorem K_in (t t' : X.WT) : (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
    wordRd laws (X.wholeLifts.cross t t') = wordRd laws (X.wholeLifts.cross t t') := by
  have h : (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫ ((wordRd laws (X.projR t) ⊗ₘ
      wordRd laws (X.projR t')) ≫ wcm hY t t' ≫ (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t))) =
      (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫ wcm hY t t' ≫
        (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) := by
    rw [← Category.assoc, PP_idem hY]
  rw [wordRd_cross hY]
  exact h

/-- **The passage of a whole type through the ambient word of another is natural for the product of the other**, on
the opened words. -/
theorem passPhys_mul_w (t t' : X.WT) :
    ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws (X.wholeLifts.mul t')) ≫
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1) =
    wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c))
        ((X.host t'.1 ++ X.host t'.1) ++ (X.host t'.1 ++ X.host t'.1)) ≫
      (wordRd laws (X.wholeLifts.mul t') ▷ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)) := by
  -- the passage of `t'` through the ambient word of `t` is natural for the product of `t'`
  have hcab := wcable_mul (Mw_proj hY t') (Mw_supp hY t') (fun c => Pw_mul hY t' c) (X.host t.1 ++ X.host t.1)
  have hY' : (wordRd laws (X.wholeLifts.mul t') ▷ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)) ≫
      wordRd laws (X.wholeLifts.cross t' t) =
      twoCable (wordRd laws (X.wholeLifts.cross t' t)) (wordRd laws (X.wholeLifts.cross t' t)) ≫
        ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws (X.wholeLifts.mul t')) := by
    have e1 : ((⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ◁ wordRd laws (X.projR t)) ≫
        wcable laws (wordRd laws (X.projR t')) (fun c => wordRd laws (X.passR t' c)) (X.host t.1 ++ X.host t.1) ≫
          (wordRd laws (X.projR t) ▷ (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws)) =
        wcable laws (wordRd laws (X.projR t')) (fun c => wordRd laws (X.passR t' c)) (X.host t.1 ++ X.host t.1) ≫
          (wordRd laws (X.projR t) ▷ (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws)) := by
      rw [← Category.assoc, passPhys_comm_proj hY t' t, Category.assoc, ← MonoidalCategory.comp_whiskerRight,
        Pt_idem hY]
    rw [K_eq_right hY t' t, Structure.twoCable_comp_whiskerRight, e1, ← Structure.twoCable_comp_whiskerRight_out,
      reassoc_of% hcab, MonoidalCategory.whisker_exchange, Category.assoc]
  have hrev := Structure.whiskerLeft_mul_of_reverse (A := (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws))
    (B := (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws)) (wordRd laws (X.wholeLifts.cross t t'))
    (wordRd laws (X.wholeLifts.cross t' t)) (wordRd laws (X.wholeLifts.mul t')) (Pt_idem hY t) (Pt_idem hY t')
    (wordRd_cross_inv hY t t') (wordRd_cross_inv hY t' t) (K_out hY t t') (Mw_supp hY t') (Mw_proj hY t')
    (by rw [hY']; unfold twoCable; simp only [Category.assoc])
  have hL : ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws (X.wholeLifts.mul t')) ≫
      wordRd laws (X.wholeLifts.cross t t') =
      ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws (X.wholeLifts.mul t')) ≫
        wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1) := by
    rw [K_eq_left hY t t', ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Mw_proj hY]
  have hR : (α_ _ _ _).inv ≫ (wordRd laws (X.wholeLifts.cross t t') ▷ (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws)) ≫
      (α_ _ _ _).hom ≫ ((⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ◁ wordRd laws (X.wholeLifts.cross t t')) ≫
        (α_ _ _ _).inv ≫ (wordRd laws (X.wholeLifts.mul t') ▷ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)) =
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c))
          ((X.host t'.1 ++ X.host t'.1) ++ (X.host t'.1 ++ X.host t'.1)) ≫
        (wordRd laws (X.wholeLifts.mul t') ▷ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)) := by
    rw [wcable_append (Pt_idem hY t) (Pw_supp hY t), K_eq_right hY t t']
    have e2 := reassoc_of% (Structure.cab_tensorHom_whiskerRight (wordRd laws (X.projR t')) (wordRd laws (X.projR t'))
      (wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1))
      (wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1)))
    unfold cab at e2 ⊢
    simp only [Category.assoc] at e2 ⊢
    rw [← e2, ← MonoidalCategory.comp_whiskerRight, Mw_supp hY]
  rw [← hL, hrev]
  exact hR

/-- **The passage of a whole type through the ambient word of another is natural for the product of the other**
(the law `pass_natural_mul`). -/
theorem passPhys_natural_mul (t t' : X.WT) :
    ocomp laws (X.wholeLifts.passPhys t (X.wholeLifts.word t'))
        (otensor laws (oid laws (X.wholeLifts.word t)) (X.wholeLifts.mul t')) =
      ocomp laws (otensor laws (X.wholeLifts.mul t') (oid laws (X.wholeLifts.word t)))
        (X.wholeLifts.passPhys t (X.wholeLifts.word t' ++ X.wholeLifts.word t')) := by
  have hL := X.obimod_passPhysW t (X.wholeLifts.word t')
  have hL2 := X.obimod_passPhysW t (X.wholeLifts.word t' ++ X.wholeLifts.word t')
  have hM := X.obimod_mulW t'
  refine wordRd_injective laws (obimod_ocomp hL (obimod_otensor (obimod_oid laws _) hM))
    (obimod_ocomp (obimod_otensor hM (obimod_oid laws _)) hL2) ?_
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hM) hL,
    wordRd_ocomp laws hL2 (obimod_otensor hM (obimod_oid laws _)), wordRd_otensor laws (obimod_oid laws _) hM,
    wordRd_otensor laws hM (obimod_oid laws _), wordRd_oid, wordRd_passPhys, wordRd_passPhys,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
  exact passPhys_mul_w hY t t'

/-- **The passage of a whole type through the ambient word of another flips the unit of the other**, on the opened
words. -/
theorem passPhys_unit_w (t t' : X.WT) :
    ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws (X.wholeLifts.unit t')) ≫
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1) =
    (ρ_ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)).hom ≫ (λ_ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)).inv ≫
      (wordRd laws (X.wholeLifts.unit t') ⊗ₘ wordRd laws (X.projR t)) := by
  have hcab := wcable_unit (Uw_proj hY t') (fun c => Pw_unit hY t' c) (X.host t.1 ++ X.host t.1)
  have hY' : (wordRd laws (X.wholeLifts.unit t') ▷ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)) ≫
      wordRd laws (X.wholeLifts.cross t' t) =
      (λ_ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)).hom ≫ wordRd laws (X.projR t) ≫
        (ρ_ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)).inv ≫
          ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws (X.wholeLifts.unit t')) := by
    rw [K_eq_right hY t' t, reassoc_of% hcab, MonoidalCategory.whisker_exchange,
      ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
  have hrev := Structure.whiskerLeft_unit_of_reverse (A := (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws))
    (B := (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws)) (wordRd laws (X.wholeLifts.cross t t'))
    (wordRd laws (X.wholeLifts.cross t' t)) (wordRd laws (X.wholeLifts.unit t')) (wordRd_cross_inv hY t' t)
    (K_in hY t t') (Uw_proj hY t') hY'
  have hL : ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws (X.wholeLifts.unit t')) ≫
      wordRd laws (X.wholeLifts.cross t t') =
      ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws (X.wholeLifts.unit t')) ≫
        wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1) := by
    rw [K_eq_left hY t t', ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Uw_proj hY]
  rw [← hL, hrev, MonoidalCategory.tensorHom_def]

/-- **The passage of a whole type through the ambient word of another flips the unit of the other** (the law
`pass_natural_unit`). -/
theorem passPhys_natural_unit (t t' : X.WT) :
    ocomp laws (X.wholeLifts.passPhys t (X.wholeLifts.word t'))
        (otensor laws (oid laws (X.wholeLifts.word t)) (X.wholeLifts.unit t')) =
      ocast R (by simp) rfl (otensor laws (X.wholeLifts.unit t') (X.wholeLifts.proj t)) := by
  have hL := X.obimod_passPhysW t (X.wholeLifts.word t')
  have hU := X.obimod_unitW t'
  have hQ := X.obimod_projR t
  have e : eqToHom (show (⟨(X.host t.1 ++ X.host t.1) ++ []⟩ : WordCat laws) =
      𝟙_ (WordCat laws) ⊗ ⟨X.host t.1 ++ X.host t.1⟩ from congrArg WordCat.mk (List.append_nil _)) =
        (ρ_ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)).hom ≫
          (λ_ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)).inv := by
    rw [show (λ_ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)).inv = 𝟙 _ from rfl, Category.comp_id]
    rfl
  have key : ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws (X.wholeLifts.unit t')) ≫
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1) =
      eqToHom (show (⟨(X.host t.1 ++ X.host t.1) ++ []⟩ : WordCat laws) =
        𝟙_ (WordCat laws) ⊗ ⟨X.host t.1 ++ X.host t.1⟩ from congrArg WordCat.mk (List.append_nil _)) ≫
        (wordRd laws (X.wholeLifts.unit t') ⊗ₘ wordRd laws (X.projR t)) := by
    rw [e, Category.assoc]
    exact passPhys_unit_w hY t t'
  refine wordRd_injective laws (obimod_ocomp hL (obimod_otensor (obimod_oid laws _) hU))
    (obimod_ocast _ _ (obimod_otensor hU hQ)) ?_
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hU) hL, wordRd_otensor laws (obimod_oid laws _) hU,
    wordRd_oid, wordRd_passPhys, MonoidalCategory.id_tensorHom, wordRd_ocast, wordRd_otensor laws hU hQ]
  simp only [eqToHom_refl, Category.comp_id]
  exact key

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
