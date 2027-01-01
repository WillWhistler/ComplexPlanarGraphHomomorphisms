module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftCross
public import SymPlGH.Evaluation.Odd.Record.PassageWord

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages of the whole lifts of realized vacua through the letters

Lemma 15.16 (the passages of the whole lifted vacuum through the letters: unitary on the
range, natural for the product and the unit), Lemma 15.17 (the cut by an incidence).

For realized vacua at a component with their laws in the corner, the passage of a whole type through a letter is the
cut, by the incidence of the type, of the passage of its whole block in the corner (`rep_wholeMap`). Arrows of the
corner with representatives agree after the cut (`cut_eq_of_rep`), so the laws of the passages of the whole blocks
give the record laws of the passages: the range (`passR_proj`), the unitarity (`passR_unitary`), the naturality for the
product (`passR_mul`, with the passage of two copies of the type, `passWord_pair`) and for the unit (`passR_unit`).
-/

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

/-- **Arrows of the corner with representatives agree after a cut below the component.** -/
theorem cut_eq_of_rep {A B : X.Cat} (hA : X.IsCut A) {φ ψ : A ⟶ B} {F G : A.obj.obj.X ⟶ B.obj.obj.X}
    (hφ : Corner.Rep φ F) (hψ : Corner.Rep ψ G) (h : φ = ψ) {z : 𝟙_ (WordCat laws) ⟶ 𝟙_ (WordCat laws)}
    (hoz : X.oW ≫ z = z) : cutBy z F = cutBy z G := by
  rw [← cutBy_und hA hφ hoz, ← cutBy_und hA hψ hoz, h]

/-- The central word element is self-adjoint. -/
theorem zW_adj (v : X.V) (d : X.Inc v) :
    (wordDagger laws).adjoint (wordCentral laws (X.z_central v d)) = wordCentral laws (X.z_central v d) :=
  (X.incComp v d).oW_adj

/-- The vacuum unit absorbs the central word element. -/
theorem oW_zW (v : X.V) (d : X.Inc v) :
    X.oW ≫ wordCentral laws (X.z_central v d) = wordCentral laws (X.z_central v d) :=
  X.oW_incComp v d

/-- The word reading of the whole passage, in terms of the block passage. -/
theorem wordRd_passR' (t : X.WT) (c : Fin R.letters) : wordRd laws (X.passR t c) =
    cutBy (wordCentral laws (X.z_central t.1 t.2.2.2)) (wordRd laws (X.wpassR t.1 t.2.1 t.2.2.1 c)) := by
  rw [passR, wordRd_ocut_eq (X.z_central _ _) (X.obimod_wpassR _ _ _ _)]

/-! ### The passage of two copies of a whole type -/

/-- The passage of a one-type word past a letter is the whole passage. -/
theorem heq_passWord_single (t : X.WT) (c : Fin R.letters) :
    HEq (X.wholeLifts.passWord c [t]) (X.passR t c) := by
  have hP := X.obimod_passR t c
  have k1 : HEq (otensor laws (X.passR t c) (oid laws (X.wholeLifts.wword []))) (X.passR t c) :=
    (heq_of_eq (otensor_oid_nil laws _ hP.1)).trans (heq_ocast _ _ _)
  have k2 : HEq (otensor laws (oid laws (X.wholeLifts.word t)) (X.wholeLifts.passWord c []))
      (oid laws (X.wholeLifts.word t ++ [c])) :=
    (heq_otensor rfl rfl (by simp [WholeLifts.wword]) (by simp [WholeLifts.wword]) HEq.rfl (heq_ocast _ _ _)).trans
      (heq_of_eq (otensor_oid_oid laws _ _))
  exact ((heq_ocast _ _ _).trans (heq_ocomp rfl (by simp [WholeLifts.wword]) (by simp [WholeLifts.wword]) k1
    ((heq_ocast _ _ _).trans k2))).trans (heq_of_eq (ocomp_oid_right laws _))

/-- **The passage of two whole types through a letter**: the second passes first. -/
theorem passWord_pair (t t' : X.WT) (c : Fin R.letters) :
    (ocast R (by simp [WholeLifts.wword]) (by simp [WholeLifts.wword]) (X.wholeLifts.passWord c [t, t']) :
      R.OMap ((X.host t.1 ++ X.host t.1 ++ (X.host t'.1 ++ X.host t'.1)) ++ [c])
        ([c] ++ (X.host t.1 ++ X.host t.1 ++ (X.host t'.1 ++ X.host t'.1)))) =
      ocast R (List.append_assoc _ _ _).symm (List.append_assoc _ _ _)
        (ocomp laws (otensor laws (X.passR t c) (oid laws (X.host t'.1 ++ X.host t'.1)))
          (ocast R rfl (List.append_assoc _ _ _).symm
            (otensor laws (oid laws (X.host t.1 ++ X.host t.1)) (X.passR t' c)))) := by
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans ((heq_ocast _ _ _).trans ?_)
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  refine heq_ocomp (by simp [WholeLifts.wword]) (by simp [WholeLifts.wword]) (by simp [WholeLifts.wword])
    (heq_otensor rfl rfl (by simp [WholeLifts.wword]) (by simp [WholeLifts.wword]) HEq.rfl
      (heq_oid (by simp [WholeLifts.wword]))) ?_
  exact (heq_ocast _ _ _).trans ((heq_otensor rfl rfl (by simp [WholeLifts.wword]) (by simp [WholeLifts.wword]) HEq.rfl
    (heq_passWord_single t' c)).trans (heq_ocast _ _ _).symm)

/-- Closes the bimodule conditions of composites of passages and identities. -/
local macro "obimod_pp" : tactic =>
  `(tactic| (repeat' (first
    | with_reducible apply obimod_ocomp | with_reducible apply obimod_otensor | with_reducible apply obimod_ocast
    | with_reducible apply obimod_oid | with_reducible apply RecordVacua.obimod_passR)))

/-- The word reading of the passage of a pair of types past a letter is the two-cable of the
    readings of the two passages. -/
theorem wordRd_passPair (t t' : X.WT) (c : Fin R.letters) :
    wordRd laws (ocast R (List.append_assoc _ _ _).symm (List.append_assoc _ _ _)
        (ocomp laws (otensor laws (X.passR t c) (oid laws (X.host t'.1 ++ X.host t'.1)))
          (ocast R rfl (List.append_assoc _ _ _).symm
            (otensor laws (oid laws (X.host t.1 ++ X.host t.1)) (X.passR t' c))))) =
      twoCable (wordRd laws (X.passR t' c)) (wordRd laws (X.passR t c)) := by
  unfold twoCable
  simp (disch := obimod_pp) only [wordRd_ocomp, wordRd_otensor, wordRd_ocast, wordRd_oid]
  simp only [eqToHom_refl, eqToHom_word_assoc, eqToHom_word_assoc_symm, Category.id_comp, Category.comp_id,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, Category.assoc]
  rw [show (α_ (⟨[c]⟩ : WordCat laws) ⟨X.host t.1 ++ X.host t.1⟩ ⟨X.host t'.1 ++ X.host t'.1⟩).hom = 𝟙 _ from rfl,
    Category.comp_id]

variable {Y : X.Vacua} (hY : Y.Laws)
include hY

/-- **The passage of the whole block of the corner through a letter** is represented by the record whole passage. -/
theorem rep_wholeMap (c : Fin R.letters) (v : X.V) (i j : X.ι v) :
    Corner.Rep ((Vacua.letter hY c).wholeMap ⟨v, i⟩ ⟨v, j⟩) (wordRd laws (X.wpassR v i j c) :) := by
  rw [RangeVacua.Letter.wholeMap_eq, wordRd_wpassR, wordRd_bpassR, wordRd_bpassR]
  simp only [Vacua.rv_bQ, Vacua.letter_pass]
  have hb : ∀ k : X.ι v, Corner.Rep ((X.cQ v k ▷ X.K [c]) ≫ X.cpass v c ≫ (X.K [c] ◁ X.cQ v k))
      ((wordRd laws (X.Q v k) ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (X.pass v c) ≫
        ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws (X.Q v k))) :=
    fun k => Corner.rep_comp (Corner.rep_whiskerRight (X.rep_cQ v k) _)
      (Corner.rep_comp (X.rep_cpass v c) (Corner.rep_whiskerLeft _ (X.rep_cQ v k)))
  unfold twoCable
  exact Corner.rep_comp (Corner.rep_associator_hom _ _ _) (Corner.rep_comp (Corner.rep_whiskerLeft _ (hb j))
    (Corner.rep_comp (Corner.rep_associator_inv _ _ _) (Corner.rep_comp (Corner.rep_whiskerRight (hb i) _)
      (Corner.rep_associator_hom _ _ _))))

/-! ### The range and the unitarity of the passages -/

/-- The block passage absorbs the block projection. -/
theorem bp_absorb (v : X.V) (k : X.ι v) (c : Fin R.letters) :
    (wordRd laws (X.Q v k) ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (X.bpassR v k c) = wordRd laws (X.bpassR v k c) := by
  rw [wordRd_bpassR, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, wQ_idem hY]

/-- **The passage of a whole type is supported on its range** (the law `pass_proj`). -/
theorem passR_proj (t : X.WT) (c : Fin R.letters) :
    ocomp laws (X.passR t c) (otensor laws (X.projR t) (oid laws [c])) = X.passR t c := by
  have hw : (wordRd laws (X.projR t) ⊗ₘ 𝟙 (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (X.passR t c) =
      wordRd laws (X.passR t c) := by
    rw [MonoidalCategory.tensorHom_id, wordRd_projR, wordRd_passR, cutBy_whiskerRight, cutBy_comp (X.zW_idem _ _),
      Structure.whiskerRight_twoCable, bp_absorb hY, bp_absorb hY]
  refine wordRd_injective laws (obimod_ocomp (X.obimod_passR t c)
    (obimod_otensor (X.obimod_projR t) (obimod_oid laws [c]))) (X.obimod_passR t c) ?_
  rw [wordRd_ocomp laws (obimod_otensor (X.obimod_projR t) (obimod_oid laws [c])) (X.obimod_passR t c),
    wordRd_otensor laws (X.obimod_projR t) (obimod_oid laws [c]), wordRd_oid]
  exact hw

/-- The whole passage is unitary on the cut projections. -/
theorem wpass_unitary_cut (t : X.WT) (c : Fin R.letters) :
    cutBy (wordCentral laws (X.z_central t.1 t.2.2.2)) (wordRd laws (X.wpassR t.1 t.2.1 t.2.2.1 c) ≫
      (wordDagger laws).adjoint (wordRd laws (X.wpassR t.1 t.2.1 t.2.2.1 c))) =
    cutBy (wordCentral laws (X.z_central t.1 t.2.2.2))
      ((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) ⊗ₘ 𝟙 (⟨[c]⟩ : WordCat laws)) := by
  have h := (Vacua.letter hY c).wholeMap_unitary ⟨t.1, t.2.1⟩ ⟨t.1, t.2.2.1⟩
  rw [Vacua.rv_bQ, Vacua.rv_bQ] at h
  have hsrc := X.isCut_tensor (X.isCut_HH t.1 t.1) (X.isCut_K [c])
  have htgt := X.isCut_tensor (X.isCut_K [c]) (X.isCut_HH t.1 t.1)
  exact X.cut_eq_of_rep hsrc (Corner.rep_comp (rep_wholeMap hY c t.1 t.2.1 t.2.2.1)
      (rep_adjoint' hsrc htgt (rep_wholeMap hY c t.1 t.2.1 t.2.2.1)))
    (Corner.rep_tensorHom (Corner.rep_tensorHom (X.rep_cQ _ _) (X.rep_cQ _ _)) (Corner.rep_id _)) h
    (X.oW_zW _ _)

/-- The adjoint whole passage is unitary on the cut projections. -/
theorem wpass_unitary_cut' (t : X.WT) (c : Fin R.letters) :
    cutBy (wordCentral laws (X.z_central t.1 t.2.2.2))
      ((wordDagger laws).adjoint (wordRd laws (X.wpassR t.1 t.2.1 t.2.2.1 c)) ≫
        wordRd laws (X.wpassR t.1 t.2.1 t.2.2.1 c)) =
    cutBy (wordCentral laws (X.z_central t.1 t.2.2.2))
      (𝟙 (⟨[c]⟩ : WordCat laws) ⊗ₘ (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1))) := by
  have h := (Vacua.letter hY c).wholeMap_unitary' ⟨t.1, t.2.1⟩ ⟨t.1, t.2.2.1⟩
  rw [Vacua.rv_bQ, Vacua.rv_bQ] at h
  have hsrc := X.isCut_tensor (X.isCut_HH t.1 t.1) (X.isCut_K [c])
  have htgt := X.isCut_tensor (X.isCut_K [c]) (X.isCut_HH t.1 t.1)
  exact X.cut_eq_of_rep htgt (Corner.rep_comp (rep_adjoint' hsrc htgt (rep_wholeMap hY c t.1 t.2.1 t.2.2.1))
      (rep_wholeMap hY c t.1 t.2.1 t.2.2.1))
    (Corner.rep_tensorHom (Corner.rep_id _) (Corner.rep_tensorHom (X.rep_cQ _ _) (X.rep_cQ _ _))) h
    (X.oW_zW _ _)

/-- **The passage of a whole type is unitary on its range** (the law `pass_unitary`). -/
theorem passR_unitary (t : X.WT) (c : Fin R.letters) :
    ocomp laws (oadj laws (X.passR t c)) (X.passR t c) = otensor laws (X.projR t) (oid laws [c]) ∧
      ocomp laws (X.passR t c) (oadj laws (X.passR t c)) = otensor laws (oid laws [c]) (X.projR t) := by
  have hP := X.obimod_passR t c
  have hQ := X.obimod_projR t
  constructor
  · have key : wordRd laws (X.passR t c) ≫ (wordDagger laws).adjoint (wordRd laws (X.passR t c)) =
        wordRd laws (X.projR t) ⊗ₘ 𝟙 (⟨[c]⟩ : WordCat laws) := by
      rw [wordRd_passR', adjoint_cutBy (X.zW_adj _ _), cutBy_comp (X.zW_idem _ _), wpass_unitary_cut hY,
        wordRd_projR, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id, cutBy_whiskerRight]
    refine wordRd_injective laws (obimod_ocomp (obimod_oadj laws hP) hP) (obimod_otensor hQ (obimod_oid laws [c])) ?_
    rw [wordRd_ocomp laws hP (obimod_oadj laws hP), wordRd_oadj laws hP, wordRd_otensor laws hQ (obimod_oid laws [c]),
      wordRd_oid]
    exact key
  · have key : (wordDagger laws).adjoint (wordRd laws (X.passR t c)) ≫ wordRd laws (X.passR t c) =
        𝟙 (⟨[c]⟩ : WordCat laws) ⊗ₘ wordRd laws (X.projR t) := by
      rw [wordRd_passR', adjoint_cutBy (X.zW_adj _ _), cutBy_comp (X.zW_idem _ _), wpass_unitary_cut' hY,
        wordRd_projR, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom,
        whiskerLeft_cutBy (X.zW_comm _ _ [c])]
    refine wordRd_injective laws (obimod_ocomp hP (obimod_oadj laws hP)) (obimod_otensor (obimod_oid laws [c]) hQ) ?_
    rw [wordRd_ocomp laws (obimod_oadj laws hP) hP, wordRd_oadj laws hP, wordRd_otensor laws (obimod_oid laws [c]) hQ,
      wordRd_oid]
    exact key

/-- The whole passage is natural for the cut whole product. -/
theorem wpass_mul_cut (t : X.WT) (c : Fin R.letters) :
    cutBy (wordCentral laws (X.z_central t.1 t.2.2.2))
      ((wordRd laws (X.wmulR t.1 t.2.1 t.2.2.1) ▷ (⟨[c]⟩ : WordCat laws)) ≫
        wordRd laws (X.wpassR t.1 t.2.1 t.2.2.1 c)) =
    cutBy (wordCentral laws (X.z_central t.1 t.2.2.2))
      (twoCable (wordRd laws (X.wpassR t.1 t.2.1 t.2.2.1 c)) (wordRd laws (X.wpassR t.1 t.2.1 t.2.2.1 c)) ≫
        ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws (X.wmulR t.1 t.2.1 t.2.2.1))) := by
  have h := (Vacua.letter hY c).wholeMap_mul ⟨t.1, t.2.1⟩ ⟨t.1, t.2.2.1⟩
  have hW := rep_wholeMap hY c t.1 t.2.1 t.2.2.1
  have hM := rep_wholeMul hY t.1 t.2.1 t.2.2.1
  unfold twoCable
  simp only [Category.assoc]
  exact X.cut_eq_of_rep (X.isCut_tensor (X.isCut_tensor (X.isCut_HH t.1 t.1) (X.isCut_HH t.1 t.1)) (X.isCut_K [c]))
    (Corner.rep_comp (Corner.rep_whiskerRight hM (X.K [c])) hW)
    (Corner.rep_comp (Corner.rep_associator_hom _ _ _) (Corner.rep_comp (Corner.rep_whiskerLeft (X.H t.1 ⊗ X.H t.1) hW)
      (Corner.rep_comp (Corner.rep_associator_inv _ _ _)
        (Corner.rep_comp (Corner.rep_whiskerRight hW (X.H t.1 ⊗ X.H t.1))
        (Corner.rep_comp (Corner.rep_associator_hom _ _ _) (Corner.rep_whiskerLeft (X.K [c]) hM)))))) h (X.oW_zW _ _)

/-- The passages of a whole type are natural for its product, on the opened words. -/
theorem Pw_mul (t : X.WT) (c : Fin R.letters) :
    (wordRd laws (ocut R (X.z t.1 t.2.2.2) (X.sqrtb t.1 • X.wmulR t.1 t.2.1 t.2.2.1)) ▷ (⟨[c]⟩ : WordCat laws)) ≫
      wordRd laws (X.passR t c) =
    twoCable (wordRd laws (X.passR t c)) (wordRd laws (X.passR t c)) ≫
      ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws (ocut R (X.z t.1 t.2.2.2) (X.sqrtb t.1 • X.wmulR t.1 t.2.1 t.2.2.1))) := by
  have hm := X.obimod_wmulR t.1 t.2.1 t.2.2.1
  have hsm : R.OBimod laws (X.sqrtb t.1 • X.wmulR t.1 t.2.1 t.2.2.1) := obimod_smul _ hm
  rw [wordRd_ocut_eq (X.z_central _ _) hsm, wordRd_smul laws _ hm hsm, cutBy_smul, wordRd_passR',
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    cutBy_whiskerRight, cutBy_comp (X.zW_idem _ _), twoCable_cutBy (X.zW_idem _ _) (X.zW_comm _ _ _),
    whiskerLeft_cutBy (X.zW_comm _ _ [c]), cutBy_comp (X.zW_idem _ _), wpass_mul_cut hY]

/-- **The passages of a whole type are natural for its product** (the law `pass_mul`). -/
theorem passR_mul (t : X.WT) (c : Fin R.letters) :
    ocomp laws (X.passR t c) (otensor laws (X.wholeLifts.mul t) (oid laws [c])) =
      ocomp laws (otensor laws (oid laws [c]) (X.wholeLifts.mul t))
        (ocast R (by simp [WholeLifts.wword]) (by simp [WholeLifts.wword]) (X.wholeLifts.passWord c [t, t])) := by
  rw [passWord_pair t t c]
  have hP := X.obimod_passR t c
  have hm := X.obimod_wmulR t.1 t.2.1 t.2.2.1
  have hsm : R.OBimod laws (X.sqrtb t.1 • X.wmulR t.1 t.2.1 t.2.2.1) := obimod_smul _ hm
  have hM : R.OBimod laws (X.wholeLifts.mul t) := obimod_ocut (X.z_central _ _) hsm
  have key : (wordRd laws (ocut R (X.z t.1 t.2.2.2) (X.sqrtb t.1 • X.wmulR t.1 t.2.1 t.2.2.1)) ⊗ₘ
      𝟙 (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (X.passR t c) =
      twoCable (wordRd laws (X.passR t c)) (wordRd laws (X.passR t c)) ≫
        (𝟙 (⟨[c]⟩ : WordCat laws) ⊗ₘ
          wordRd laws (ocut R (X.z t.1 t.2.2.2) (X.sqrtb t.1 • X.wmulR t.1 t.2.1 t.2.2.1))) := by
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    exact Pw_mul hY t c
  have hpair : R.OBimod laws (ocast R (List.append_assoc _ _ _).symm (List.append_assoc _ _ _)
      (ocomp laws (otensor laws (X.passR t c) (oid laws (X.host t.1 ++ X.host t.1)))
        (ocast R rfl (List.append_assoc _ _ _).symm
          (otensor laws (oid laws (X.host t.1 ++ X.host t.1)) (X.passR t c))))) :=
    obimod_ocast _ _ (obimod_ocomp (obimod_otensor hP (obimod_oid laws _))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hP)))
  refine wordRd_injective laws (obimod_ocomp hP (obimod_otensor hM (obimod_oid laws [c])))
    (obimod_ocomp (obimod_otensor (obimod_oid laws [c]) hM) hpair) ?_
  rw [wordRd_ocomp laws (obimod_otensor hM (obimod_oid laws [c])) hP, wordRd_otensor laws hM (obimod_oid laws [c]),
    wordRd_oid, wordRd_ocomp laws hpair (obimod_otensor (obimod_oid laws [c]) hM), wordRd_passPair,
    wordRd_otensor laws (obimod_oid laws [c]) hM, wordRd_oid]
  exact key

/-- The whole passage is natural for the cut whole unit. -/
theorem wpass_unit_cut (t : X.WT) (c : Fin R.letters) :
    cutBy (wordCentral laws (X.z_central t.1 t.2.2.2))
      ((wordRd laws (X.wunitR t.1 t.2.1 t.2.2.1) ▷ (⟨[c]⟩ : WordCat laws)) ≫
        wordRd laws (X.wpassR t.1 t.2.1 t.2.2.1 c)) =
    cutBy (wordCentral laws (X.z_central t.1 t.2.2.2))
      ((λ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[c]⟩ : WordCat laws)).inv ≫
        ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws (X.wunitR t.1 t.2.1 t.2.2.1))) := by
  have h := (Vacua.letter hY c).wholeMap_unit ⟨t.1, t.2.1⟩ ⟨t.1, t.2.2.1⟩
  have hW := rep_wholeMap hY c t.1 t.2.1 t.2.2.1
  have hU := rep_wholeUnit hY t.1 t.2.1 t.2.2.1
  exact X.cut_eq_of_rep (X.isCut_tensor X.isCut_unit (X.isCut_K [c]))
    (Corner.rep_comp (Corner.rep_whiskerRight hU (X.K [c])) hW)
    (Corner.rep_comp (Corner.rep_leftUnitor_hom _) (Corner.rep_comp (Corner.rep_rightUnitor_inv _)
      (Corner.rep_whiskerLeft (X.K [c]) hU))) h (X.oW_zW _ _)

/-- The passages of a whole type flip its unit, on the opened words. -/
theorem Pw_unit (t : X.WT) (c : Fin R.letters) :
    (wordRd laws (ocut R (X.z t.1 t.2.2.2) ((X.sqrtb t.1)⁻¹ • X.wunitR t.1 t.2.1 t.2.2.1)) ▷
      (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (X.passR t c) =
    (λ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[c]⟩ : WordCat laws)).inv ≫
      ((⟨[c]⟩ : WordCat laws) ◁
        wordRd laws (ocut R (X.z t.1 t.2.2.2) ((X.sqrtb t.1)⁻¹ • X.wunitR t.1 t.2.1 t.2.2.1))) := by
  have hu := X.obimod_wunitR t.1 t.2.1 t.2.2.1
  have hsu : R.OBimod laws ((X.sqrtb t.1)⁻¹ • X.wunitR t.1 t.2.1 t.2.2.1) := obimod_smul _ hu
  rw [wordRd_ocut_eq (X.z_central _ _) hsu, wordRd_smul laws _ hu hsu, cutBy_smul, wordRd_passR',
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    Linear.comp_smul, cutBy_whiskerRight, cutBy_comp (X.zW_idem _ _), whiskerLeft_cutBy (X.zW_comm _ _ [c]),
    Structure.comp_cutBy, Structure.comp_cutBy, wpass_unit_cut hY]

/-- **The passages of a whole type flip its unit** (the law `pass_unit`). -/
theorem passR_unit (t : X.WT) (c : Fin R.letters) :
    ocomp laws (X.passR t c) (otensor laws (X.wholeLifts.unit t) (oid laws [c])) =
      ocast R (by simp) rfl (otensor laws (oid laws [c]) (X.wholeLifts.unit t)) := by
  have hP := X.obimod_passR t c
  have hu := X.obimod_wunitR t.1 t.2.1 t.2.2.1
  have hsu : R.OBimod laws ((X.sqrtb t.1)⁻¹ • X.wunitR t.1 t.2.1 t.2.2.1) := obimod_smul _ hu
  have hU : R.OBimod laws (X.wholeLifts.unit t) := obimod_ocut (X.z_central _ _) hsu
  have key : (wordRd laws (ocut R (X.z t.1 t.2.2.2) ((X.sqrtb t.1)⁻¹ • X.wunitR t.1 t.2.1 t.2.2.1)) ⊗ₘ
      𝟙 (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (X.passR t c) =
      𝟙 (⟨[c]⟩ : WordCat laws) ⊗ₘ
        wordRd laws (ocut R (X.z t.1 t.2.2.2) ((X.sqrtb t.1)⁻¹ • X.wunitR t.1 t.2.1 t.2.2.1)) := by
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, Pw_unit hY t c,
      show (λ_ (⟨[c]⟩ : WordCat laws)).hom = 𝟙 _ from rfl, show (ρ_ (⟨[c]⟩ : WordCat laws)).inv = 𝟙 _ from rfl,
      Category.id_comp, Category.id_comp]
  refine wordRd_injective laws (obimod_ocomp hP (obimod_otensor hU (obimod_oid laws [c])))
    (obimod_ocast _ _ (obimod_otensor (obimod_oid laws [c]) hU)) ?_
  rw [wordRd_ocomp laws (obimod_otensor hU (obimod_oid laws [c])) hP, wordRd_otensor laws hU (obimod_oid laws [c]),
    wordRd_oid, wordRd_ocast, wordRd_otensor laws (obimod_oid laws [c]) hU, wordRd_oid]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact key

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
