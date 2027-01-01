module

public import SymPlGH.Evaluation.Odd.Structure.CutMidCaps
public import SymPlGH.Evaluation.Odd.Record.HostSideMirrorOf
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Structure.CentralEndCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cut of the outer letters passes the opened middle caps; the form of a vacuum from opened maps (Lemma 15.16)

Lemma 15.16 (the middle caps of two blocks), Lemma 15.17.

For opened bimodule maps of a datum: the cut `C` of the letters `d'` of the words `[d, d', d, d']` by an idempotent
opened map `p` of the empty word passes the opened middle caps `M` of two blocks (`RecordDatum.ocut_midCaps`); when
`p` is moreover self-adjoint and `e` is fixed by `C`, the adjoint cut after `M ∘ (e ⊗ e)` is absorbed
(`RecordDatum.ocut_midCaps_proj`). From these and the reading of the unit and the product, the form of a vacuum is
the cap cut by its projection (`RecordDatum.form_eq_cap_of`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
namespace RecordDatum
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (d d' : Fin R.letters)
  {p : R.OMap [] []} {κ₁ : R.OMap [d', d] []} {κ₂ : R.OMap [d, d'] []}

set_option hygiene false in
local notation "Lc" => (otensor laws (oid laws [d]) (otensor laws p (oid laws [d'])) : R.OMap [d, d'] [d, d'])

set_option hygiene false in
local notation "Cut" => (otensor laws (otensor laws (Lc) (Lc)) (oid laws []) : R.OMap [d, d', d, d'] [d, d', d, d'])

set_option hygiene false in
local notation "EE" => (otensor laws e e : R.OMap [d, d', d, d', d, d', d, d'] [d, d', d, d', d, d', d, d'])

set_option hygiene false in
local notation "CC" => (otensor laws (Cut) (Cut) : R.OMap [d, d', d, d', d, d', d, d'] [d, d', d, d', d, d', d, d'])

set_option hygiene false in
local notation "Mc" => ocomp laws
  (otensor laws (oid laws [d, d']) (otensor laws κ₂ (oid laws [d, d'])) : R.OMap [d, d', d, d', d, d'] [d, d', d, d'])
  (otensor laws (oid laws [d, d', d]) (otensor laws κ₁ (oid laws [d', d, d'])) :
    R.OMap [d, d', d, d', d, d', d, d'] [d, d', d, d', d, d'])

/-- **The cut of the letters `d'` of two blocks passes their opened middle caps.** -/
theorem ocut_midCaps (hp : R.OBimod laws p) (h₁ : R.OBimod laws κ₁) (h₂ : R.OBimod laws κ₂)
    (hpp : ocomp laws p p = p) :
    ocomp laws (Cut) (ocomp laws (Mc) (CC)) = ocomp laws (Mc) (CC) := by
  have hL : R.OBimod laws (Lc) := obimod_otensor (obimod_oid laws _) (obimod_otensor hp (obimod_oid laws _))
  have hC : R.OBimod laws (Cut) := obimod_otensor (obimod_otensor hL hL) (obimod_oid laws _)
  have hM : R.OBimod laws (Mc) := obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_otensor h₂
    (obimod_oid laws _))) (obimod_otensor (obimod_oid laws _) (obimod_otensor h₁ (obimod_oid laws _)))
  have hCC := obimod_otensor hC hC
  refine wordRd_injective laws (obimod_ocomp hC (obimod_ocomp hM hCC)) (obimod_ocomp hM hCC) ?_
  have hPP : wordRd laws p ≫ wordRd laws p = wordRd laws p := by
    rw [← wordRd_ocomp laws hp hp, hpp]
  have g := Structure.cut_midCaps (A := (⟨[d]⟩ : WordCat laws)) (B := ⟨[d']⟩) (wordRd laws p) (wordRd laws κ₁)
    (wordRd laws κ₂) hPP
  simp only [monoidalComp, MonoidalCoherence.assoc_iso,
    MonoidalCoherence.assoc'_iso, MonoidalCoherence.whiskerLeft_iso, MonoidalCoherence.whiskerRight_iso,
    MonoidalCoherence.left_iso, MonoidalCoherence.left'_iso, MonoidalCoherence.right_iso,
    MonoidalCoherence.right'_iso, MonoidalCoherence.refl_iso, MonoidalCoherence.tensor_right_iso,
    MonoidalCoherence.tensor_right'_iso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.refl_hom, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
    Category.comp_id, word_assoc_hom, word_assoc_inv, word_leftUnitor_hom, word_leftUnitor_inv,
    word_rightUnitor_hom, word_rightUnitor_inv, MonoidalCategory.whiskerLeft_eqToHom,
    MonoidalCategory.eqToHom_whiskerRight, eqToHom_trans, eqToHom_trans_assoc, Category.assoc] at g
  repeat rw [eqToHom_refl] at g
  simp only [Category.id_comp, Category.comp_id] at g
  have hM1 := obimod_otensor (obimod_oid laws [d, d', d]) (obimod_otensor h₁ (obimod_oid laws [d', d, d']))
  have hM2 := obimod_otensor (obimod_oid laws [d, d']) (obimod_otensor h₂ (obimod_oid laws [d, d']))
  have rL := (wordRd_otensor laws (obimod_oid laws [d]) (obimod_otensor hp (obimod_oid laws [d']))).trans
    (congrArg₂ (· ⊗ₘ ·) (wordRd_oid (laws := laws) [d])
      ((wordRd_otensor laws hp (obimod_oid laws [d'])).trans (congrArg₂ (· ⊗ₘ ·) rfl (wordRd_oid (laws := laws) [d']))))
  have rC := (wordRd_otensor laws (obimod_otensor hL hL) (obimod_oid laws [])).trans
    (congrArg₂ (· ⊗ₘ ·) ((wordRd_otensor laws hL hL).trans (congrArg₂ (· ⊗ₘ ·) rL rL)) (wordRd_oid (laws := laws) []))
  have rCC := (wordRd_otensor laws hC hC).trans (congrArg₂ (· ⊗ₘ ·) rC rC)
  have rM1 := (wordRd_otensor laws (obimod_oid laws [d, d', d]) (obimod_otensor h₁ (obimod_oid laws [d', d, d']))).trans
    (congrArg₂ (· ⊗ₘ ·) (wordRd_oid (laws := laws) [d, d', d])
      ((wordRd_otensor laws h₁ (obimod_oid laws [d', d, d'])).trans
        (congrArg₂ (· ⊗ₘ ·) rfl (wordRd_oid (laws := laws) [d', d, d']))))
  have rM2 := (wordRd_otensor laws (obimod_oid laws [d, d']) (obimod_otensor h₂ (obimod_oid laws [d, d']))).trans
    (congrArg₂ (· ⊗ₘ ·) (wordRd_oid (laws := laws) [d, d'])
      ((wordRd_otensor laws h₂ (obimod_oid laws [d, d'])).trans
        (congrArg₂ (· ⊗ₘ ·) rfl (wordRd_oid (laws := laws) [d, d']))))
  have e3 := (wordRd_ocomp laws hM1 hM2).trans (congrArg₂ (· ≫ ·) rM1 rM2)
  have e2 := (wordRd_ocomp laws hCC hM).trans (congrArg₂ (· ≫ ·) rCC e3)
  have e1 := (wordRd_ocomp laws (obimod_ocomp hM hCC) hC).trans (congrArg₂ (· ≫ ·) e2 rC)
  have e4 := e2
  kernel_exact e1.trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (g.trans e4.symm)))

/-- **The adjoint cut is absorbed by the middle caps after a projection fixed by the cut**, for a self-adjoint
idempotent position. -/
theorem ocut_midCaps_proj {e : R.OMap [d, d', d, d'] [d, d', d, d']} (he : R.OBimod laws e)
    (hp : R.OBimod laws p) (h₁ : R.OBimod laws κ₁) (h₂ : R.OBimod laws κ₂) (hpp : ocomp laws p p = p)
    (hpa : oadj laws p = p) (hce : ocomp laws (Cut) e = e) :
    ocomp laws (oadj laws (Cut)) (ocomp laws (Mc) (EE)) = ocomp laws (Mc) (EE) := by
  have hL : R.OBimod laws (Lc) := obimod_otensor (obimod_oid laws _) (obimod_otensor hp (obimod_oid laws _))
  have hC : R.OBimod laws (Cut) := obimod_otensor (obimod_otensor hL hL) (obimod_oid laws _)
  have hCa : oadj laws (Cut) = Cut := by
    refine wordRd_injective laws (obimod_oadj laws hC) hC ?_
    have rL := (wordRd_otensor laws (obimod_oid laws [d]) (obimod_otensor hp (obimod_oid laws [d']))).trans
      (congrArg₂ (· ⊗ₘ ·) (wordRd_oid (laws := laws) [d])
        ((wordRd_otensor laws hp (obimod_oid laws [d'])).trans
          (congrArg₂ (· ⊗ₘ ·) rfl (wordRd_oid (laws := laws) [d']))))
    have rC := (wordRd_otensor laws (obimod_otensor hL hL) (obimod_oid laws [])).trans
      (congrArg₂ (· ⊗ₘ ·) ((wordRd_otensor laws hL hL).trans (congrArg₂ (· ⊗ₘ ·) rL rL))
        (wordRd_oid (laws := laws) []))
    have hP : (wordDagger laws).adjoint (wordRd laws p) = wordRd laws p :=
      (wordRd_oadj laws hp).symm.trans (congrArg (wordRd laws) hpa)
    rw [wordRd_oadj laws hC, rC]
    repeat rw [SymPlGH.Evaluation.Odd.Structure.CentralEndCut.adjoint_tensorHom]
    repeat rw [(wordDagger laws).adjoint_id]
    have a : (wordDagger laws).adjoint (wordRd laws p ⊗ₘ 𝟙 (⟨[d']⟩ : WordCat laws)) =
        wordRd laws p ⊗ₘ 𝟙 (⟨[d']⟩ : WordCat laws) := by
      rw [SymPlGH.Evaluation.Odd.Structure.CentralEndCut.adjoint_tensorHom, (wordDagger laws).adjoint_id, hP]
    kernel_exact congrArg (fun t => ((𝟙 (⟨[d]⟩ : WordCat laws) ⊗ₘ t) ⊗ₘ (𝟙 (⟨[d]⟩ : WordCat laws) ⊗ₘ t)) ⊗ₘ
      𝟙 (⟨[]⟩ : WordCat laws)) a
  have hEE : ocomp laws (CC) (EE) = EE :=
    (otensor_ocomp_obimod laws (Cut) (Cut) e e he hC).trans (congrArg₂ (otensor laws) hce hce)
  rw [hCa, ← hEE, ocomp_assoc laws (Mc) (CC) (EE), ocomp_assoc laws (Cut),
    ocut_midCaps d d' hp h₁ h₂ hpp]


/-- **The form of a Frobenius vacuum read from opened maps is the cap cut by the projection on both legs**: when the
form is the adjoint unit after the product, the product is `m⁻¹ e ∘ M ∘ (e ⊗ e)`, the unit is `c` times a cut `C` of
an opened cup `s` and lies in the range of `e`, the adjoint cut is absorbed by `M ∘ (e ⊗ e)`, the adjoint cup after
`M` is the cap, and `conj c = m`. -/
theorem form_eq_cap_of {w : List (Fin R.letters)} {Mm : R.OMap (w ++ w) w} {rU sc : R.OMap [] w}
    {e Ct : R.OMap w w} {Mq : R.OMap (w ++ w) w} {cp : R.OMap (w ++ w) []} {Fo : R.OMap (w ++ w) []} {c m : L.K}
    (hF : Fo = ocomp laws (oadj laws rU) Mm) (hMm : Mm = m⁻¹ • ocomp laws e (ocomp laws Mq (otensor laws e e)))
    (hrU : rU = c • ocomp laws Ct sc) (hUe : ocomp laws e rU = rU) (hea : oadj laws e = e)
    (h2 : ocomp laws (oadj laws Ct) (ocomp laws Mq (otensor laws e e)) = ocomp laws Mq (otensor laws e e))
    (h3 : ocomp laws (oadj laws sc) Mq = cp) (hc : R.conj c = m) (hm : m ≠ 0) :
    Fo = ocomp laws cp (otensor laws e e) := by
  have hU' : ocomp laws (oadj laws rU) e = oadj laws rU := by
    conv_lhs => rw [← hea]
    rw [← oadj_ocomp, hUe]
  rw [hF, hMm, ocomp_smul_right, ocomp_assoc laws, hU', hrU, oadj_smul, oadj_ocomp, ocomp_smul_left,
    ← ocomp_assoc laws, h2, ocomp_assoc laws, h3, smul_smul, hc, inv_mul_cancel₀ hm, one_smul]

end RecordDatum
end SymPlGH.Evaluation.Odd.Record
