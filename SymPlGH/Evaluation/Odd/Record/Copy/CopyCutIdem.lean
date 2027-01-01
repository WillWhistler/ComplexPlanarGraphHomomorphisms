module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutStar
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutCentral
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreCopyControl

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacuum of a host of opened maps on its readings, and the idempotence of the support of a copy (Lemma 15.17)

Lemma 15.17 (the vacuum on the range of its projection with its self-passage), Lemma 15.17
(the block facts `Q Z Q = d_B⁻¹ (ηQ)^*(ηQ)` and `η Q η^* = d_B s_i`).

* `RecordDatum.rangePassageOfReadings`: the readings of a host of opened maps (`OpenedHostLaws`) with a self-crossing
  satisfying the crossing laws of a vacuum at one position (supported, unitary, an involution, natural for the
  product and the unit, braided) form a vacuum on the range of the projection (`Structure.RangePassage`);
* `RecordDatum.copyCutO_unit`, `RecordDatum.oadj_copyCutO`: the copy cut of a central idempotent copy on the
  projection takes the unit to the copy and is self-adjoint;
* `RecordDatum.sidem_of_centre`: **the support of the copy is idempotent** (`CopyCutData.s_idem`): reading
  `Q Z Q = b⁻¹ c c^*` between the unit and its adjoint, with `Z c = c`, gives `b s = b s²`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {w : List (Fin R.letters)} {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
  {X : R.OMap (w ++ w) (w ++ w)} {c : R.OMap [] w}

set_option hygiene false in
local notation "HW" => (⟨w⟩ : WordCat laws)

variable (laws) in
/-- **The vacuum of a host of opened maps on the range of its projection** (Lemma 15.17): the readings of the
projection, the product, the unit and a self-crossing with the crossing laws of a vacuum at one position. -/
def rangePassageOfReadings (hL : OpenedHostLaws laws e mul unit)
    (hsupp : (wordRd laws e ⊗ₘ wordRd laws e) ≫ wordRd laws X ≫ (wordRd laws e ⊗ₘ wordRd laws e) = wordRd laws X)
    (hunitary : wordRd laws X ≫ (wordDagger laws).adjoint (wordRd laws X) = wordRd laws e ⊗ₘ wordRd laws e)
    (hinv : wordRd laws X ≫ wordRd laws X = wordRd laws e ⊗ₘ wordRd laws e)
    (hmulX : (wordRd laws mul ▷ HW) ≫ wordRd laws X = (α_ HW HW HW).hom ≫ (HW ◁ wordRd laws X) ≫
      (α_ HW HW HW).inv ≫ (wordRd laws X ▷ HW) ≫ (α_ HW HW HW).hom ≫ (HW ◁ wordRd laws mul))
    (hunitX : (wordRd laws unit ▷ HW) ≫ wordRd laws X =
      (λ_ HW).hom ≫ wordRd laws e ≫ (ρ_ HW).inv ≫ (HW ◁ wordRd laws unit))
    (hbraid : (wordRd laws X ▷ HW) ≫ ((α_ HW HW HW).hom ≫ (HW ◁ wordRd laws X) ≫ (α_ HW HW HW).inv ≫
        (wordRd laws X ▷ HW) ≫ (α_ HW HW HW).hom) =
      ((α_ HW HW HW).hom ≫ (HW ◁ wordRd laws X) ≫ (α_ HW HW HW).inv ≫ (wordRd laws X ▷ HW) ≫
        (α_ HW HW HW).hom) ≫ (HW ◁ wordRd laws X)) :
    Structure.RangePassage (wordDagger laws) HW where
  e := wordRd laws e
  e_idem := wordRd_idem_of_omap laws hL.obimod_e hL.e_idem
  e_adj := wordRd_adj_of_omap laws hL.obimod_e hL.e_adj
  mul := wordRd laws mul
  mul_supp := wordRd_mul_supp_of_omap laws hL.obimod_e hL.obimod_mul hL.e_mul hL.mul_ee
  unit := wordRd laws unit
  unit_supp := wordRd_unit_supp_of_omap laws hL.obimod_e hL.obimod_unit hL.e_unit
  mul_assoc := wordRd_mul_assoc_of_omap laws hL.obimod_e hL.obimod_mul hL.e_idem hL.mul_ee hL.mul_assoc
  unit_mul := wordRd_unit_mul_of_omap laws hL.obimod_e hL.obimod_mul hL.obimod_unit hL.e_idem hL.mul_ee
    hL.unit_mul
  mul_unit := wordRd_mul_unit_of_omap laws hL.obimod_e hL.obimod_mul hL.obimod_unit hL.e_idem hL.mul_ee
    hL.mul_unit
  special := wordRd_special_of_omap laws hL.obimod_mul hL.special
  frobenius := wordRd_frobenius_of_omap laws hL.obimod_e hL.obimod_mul hL.e_idem hL.e_adj hL.mul_ee hL.frobenius
  self := wordRd laws X
  self_supp := hsupp
  self_unitary := hunitary
  self_adjoint := by
    have hEE : (wordRd laws e ⊗ₘ wordRd laws e) ≫ (wordDagger laws).adjoint (wordRd laws X) =
        (wordDagger laws).adjoint (wordRd laws X) := by
      have h := congrArg (wordDagger laws).adjoint hsupp
      rw [(wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_comp] at h
      have hEa : (wordDagger laws).adjoint (wordRd laws e ⊗ₘ wordRd laws e) = wordRd laws e ⊗ₘ wordRd laws e := by
        rw [MonoidalCategory.tensorHom_def, (wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_whiskerRight,
          (wordDagger laws).adjoint_whiskerLeft, wordRd_adj_of_omap laws hL.obimod_e hL.e_adj,
          ← MonoidalCategory.tensorHom_def']
        exact MonoidalCategory.tensorHom_def _ _
      rw [hEa] at h
      rw [← h]
      simp only [← Category.assoc,
        Structure.RangeMaps.tensor_proj_idem (wordRd_idem_of_omap laws hL.obimod_e hL.e_idem)]
    calc (wordDagger laws).adjoint (wordRd laws X)
        = (wordRd laws X ≫ wordRd laws X) ≫ (wordDagger laws).adjoint (wordRd laws X) := by rw [hinv, hEE]
      _ = wordRd laws X ≫ (wordRd laws e ⊗ₘ wordRd laws e) := by rw [Category.assoc, hunitary]
      _ = wordRd laws X := by
          rw [← hsupp]
          simp only [Category.assoc,
            Structure.RangeMaps.tensor_proj_idem (wordRd_idem_of_omap laws hL.obimod_e hL.e_idem)]
  self_mul := hmulX
  self_unit := by
    rw [hunitX, Iso.inv_hom_id_assoc]
  self_braid := by simpa only [Category.assoc] using hbraid

/-- **The copy cut takes the unit to the copy**: `m (c ⊗ U) = c` for a copy on the projection. -/
theorem copyCutO_unit (hL : OpenedHostLaws laws e mul unit) (hc : R.OBimod laws c) (hce : ocomp laws e c = c) :
    ocomp laws (copyCutO laws mul c) unit = c := by
  have hm := hL.obimod_mul
  have hu := hL.obimod_unit
  have hmu := wordRd_mul_unit_of_omap laws hL.obimod_e hm hu hL.e_idem hL.mul_ee hL.mul_unit
  have hcE : wordRd laws c ≫ wordRd laws e = wordRd laws c := by
    rw [← wordRd_ocomp laws hc hL.obimod_e, hce]
  refine wordRd_injective laws (obimod_ocomp (obimod_copyCutO hm hc) hu) hc ?_
  rw [wordRd_ocomp laws hu (obimod_copyCutO hm hc), wordRd_copyCutO hm hc]
  exact unit_mulByState hmu hcE

/-- **The copy cut of a central idempotent copy is self-adjoint.** -/
theorem oadj_copyCutO (hL : OpenedHostLaws laws e mul unit) (hc : R.OBimod laws c) (hce : ocomp laws e c = c)
    (hidem : ocomp laws mul (otensor laws c c) = c)
    (hcen : ocomp laws mul (ocast R (List.append_nil w) rfl (otensor laws (oid laws w) c)) = copyCutO laws mul c) :
    oadj laws (copyCutO laws mul c) = copyCutO laws mul c := by
  have he := hL.obimod_e
  have hm := hL.obimod_mul
  have hu := hL.obimod_unit
  have hQ := obimod_copyCutO hm hc
  have hstar := rd_star_of laws hc hm hu (star_of_central hL hc hce hidem hcen)
  refine wordRd_injective laws (obimod_oadj laws hQ) hQ ?_
  rw [wordRd_oadj laws hQ, wordRd_copyCutO hm hc]
  exact mulByState_adj (wordRd_idem_of_omap laws he hL.e_idem) (wordRd_adj_of_omap laws he hL.e_adj)
    (wordRd_mul_supp_of_omap laws he hm hL.e_mul hL.mul_ee)
    (wordRd_unit_mul_of_omap laws he hm hu hL.e_idem hL.mul_ee hL.unit_mul)
    (wordRd_frobenius_of_omap laws he hm hL.e_idem hL.e_adj hL.mul_ee hL.frobenius) hstar

/-- **The support of a central idempotent copy is idempotent** (`CopyCutData.s_idem`, Lemma 15.17): reading
`Q Z Q = b⁻¹ c c^*` between the unit and its adjoint, with `Q U = c`, `U^* Q = c^*`, `Z c = c` and `U^* c = b s`,
gives `b s = b s²`. -/
theorem sidem_of_centre {s : R.Reg → L.K} {b : ℕ} (hb : (b : L.K) ≠ 0) (hs : R.IsCentral s)
    (hL : OpenedHostLaws laws e mul unit) (hc : R.OBimod laws c) (hce : ocomp laws e c = c)
    (hidem : ocomp laws mul (otensor laws c c) = c)
    (hcen : ocomp laws mul (ocast R (List.append_nil w) rfl (otensor laws (oid laws w) c)) = copyCutO laws mul c)
    (hnorm : ocomp laws (oadj laws unit) c = (b : L.K) • ocut R s (oid laws []))
    (hZ : ocomp laws (osepW laws mul unit X) c = c)
    (hcentre : ocomp laws (copyCutO laws mul c) (ocomp laws (osepW laws mul unit X) (copyCutO laws mul c)) =
      ((b : L.K))⁻¹ • ocomp laws c (oadj laws c)) :
    R.prod s s = s := by
  have hu := hL.obimod_unit
  have hQu := copyCutO_unit hL hc hce
  have hQa := oadj_copyCutO hL hc hce hidem hcen
  have hstar := star_of_central hL hc hce hidem hcen
  have hgram := (gram_of_star hc hL.obimod_mul hu hstar hidem).trans hnorm
  have hss := sstar_of_central hb hs hL hc hce hidem hcen hnorm
  have hUQ : ocomp laws (oadj laws unit) (copyCutO laws mul c) = oadj laws c := by
    calc ocomp laws (oadj laws unit) (copyCutO laws mul c)
        = ocomp laws (oadj laws unit) (oadj laws (copyCutO laws mul c)) := by rw [hQa]
      _ = oadj laws (ocomp laws (copyCutO laws mul c) unit) := (oadj_ocomp laws _ _).symm
      _ = oadj laws c := by rw [hQu]
  have hcU : ocomp laws (oadj laws c) unit = (b : L.K) • ocut R s (oid laws []) := by
    calc ocomp laws (oadj laws c) unit = oadj laws (ocomp laws (oadj laws unit) c) := by
          rw [oadj_ocomp, oadj_oadj laws unit hu.1]
      _ = (b : L.K) • ocut R s (oid laws []) := by
          rw [hnorm, oadj_smul, map_natCast, oadj_ocut laws hs _ (obimod_oid laws []).2.1, hss, oadj_oid]
  have hS0 := obimod_ocut hs (obimod_oid laws [])
  have hSS : ocomp laws (ocut R s (oid laws [])) (ocut R s (oid laws [])) = ocut R (R.prod s s) (oid laws []) := by
    rw [ocomp_ocut_right laws hs _ _ hS0.1 hS0.2.1, ocomp_oid_right, ocut_ocut laws]
  have hL1 : ocomp laws (oadj laws unit) (ocomp laws (ocomp laws (copyCutO laws mul c)
      (ocomp laws (osepW laws mul unit X) (copyCutO laws mul c))) unit) = (b : L.K) • ocut R s (oid laws []) := by
    rw [← ocomp_assoc, ← ocomp_assoc, hQu, hZ, ocomp_assoc, hUQ, hgram]
  have hR : ocomp laws (oadj laws unit) (ocomp laws (ocomp laws c (oadj laws c)) unit) =
      ocomp laws (ocomp laws (oadj laws unit) c) (ocomp laws (oadj laws c) unit) := by
    simp only [ocomp_assoc]
  rw [hcentre, ocomp_smul_left, ocomp_smul_right, hR, hnorm,
    hcU, ocomp_smul_left, ocomp_smul_right, hSS, smul_smul, smul_smul,
    show ((b : L.K))⁻¹ * (b : L.K) * (b : L.K) = (b : L.K) by field_simp] at hL1
  exact ocut_oid_nil_injective (smul_right_injective _ hb hL1)

/-- **The supports of copies summing to a multiple of the unit sum to a multiple of the unit of the reference**:
from `Σ_i c_i = r U`, `U^* c_i = b s_i` and `U^* U = q`, `Σ_i s_i = (r q / b) · 1`. -/
theorem sum_supp_eq_smul_unit {ι : Type} [Fintype ι] {U : R.OMap [] w} {c : ι → R.OMap [] w}
    {s : ι → R.Reg → L.K} {b : ℕ} {r q : L.K} (hb : (b : L.K) ≠ 0) (hsum : ∑ i, c i = r • U)
    (hnorm : ∀ i, ocomp laws (oadj laws U) (c i) = (b : L.K) • ocut R (s i) (oid laws []))
    (hgram : ocomp laws (oadj laws U) U = q • oid laws []) :
    ∑ i, s i = (((b : L.K))⁻¹ * (r * q)) • R.unit := by
  have h1 : ocomp laws (oadj laws U) (∑ i, c i) = (b : L.K) • ocut R (∑ i, s i) (oid laws []) := by
    rw [ocomp_sum_right, Finset.sum_congr rfl fun i _ => hnorm i, ← Finset.smul_sum,
      ocut_sum_left (fun i => s i) (oid laws []) Finset.univ]
  rw [hsum, ocomp_smul_right, hgram, smul_smul] at h1
  have hk : ∀ k : L.K, ocut R (k • R.unit) (oid laws []) = k • oid laws [] := fun k => by
    rw [show ocut R (k • R.unit) (oid laws []) = k • ocut R R.unit (oid laws []) by
      ext p q'; simp only [ocut, leftMul, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
      ocut_unit laws]
  have h2 : ocut R ((((b : L.K))⁻¹ * (r * q)) • R.unit) (oid laws []) = ocut R (∑ i, s i) (oid laws []) := by
    rw [hk]
    refine smul_right_injective _ hb ?_
    simp only
    rw [smul_smul, ← h1, show (b : L.K) * (((b : L.K))⁻¹ * (r * q)) = r * q by field_simp]
  exact (ocut_oid_nil_injective h2).symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
