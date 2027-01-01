module

public import SymPlGH.Evaluation.Odd.Structure.CutCentreColumn
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutIdem

@[expose] public section

attribute [local simp] Function.swap

/-!
# The separability projection cut by a central copy is the projection onto the copy (Lemma 15.17)

See Lemma 15.17.

* `Structure.RangePassage.sepMorW_idem`: the separability projection of a range passage is idempotent.
* `RecordDatum.wordRowState`: the trace of the bimodules as a faithful positive state on the opened words.
* `RecordDatum.centre_of_column`: **`CopyCutData.c_centre`** for a central idempotent copy `c` on the projection of a
  host of opened maps with `U^* c = b s` and `s c = c`, when the separability projection `osepW` is a self-adjoint
  idempotent fixing `c` whose reading `sepMorW` has the centre column `m^* (1 ⊗ Z) m = b⁻¹ e`: the readings satisfy
  `Structure.cutCentre_eq_of_column` with `P = m (c ⊗ 1)`, `o` the reading of the cut by `s`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.RangePassage

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Evaluation.Symmetric (sepMorW)

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {H : C} (B : RangePassage D H)

/-- **The separability projection of a range passage is idempotent**: it is the underlying map of the loop
projection of the regular bimodule of the vacuum of the ranges. -/
theorem sepMorW_idem :
    sepMorW D B.mul B.unit B.self ≫ sepMorW D B.mul B.unit B.self = sepMorW D B.mul B.unit B.self := by
  have h := B.toVacuumPassage.regular.loopProj_idem
  rw [VacuumPassage.regular_loopProj] at h
  have hu := congrArg (DaggerKaroubi.underlying D.toComplexDagger) h
  change DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) ≫
    DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) =
    DaggerKaroubi.underlying D.toComplexDagger
      (sepMorW (DaggerKaroubi.monoidalDagger D) B.rMul B.rUnit B.rPass.map) at hu
  rwa [B.und_sepMorW] at hu

end SymPlGH.Evaluation.Odd.Structure.RangePassage

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Symmetric (sepMorW)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The trace of the bimodules as a faithful positive state** on an opened word. -/
def wordRowState (u : WordCat laws) : (wordDagger laws).toComplexDagger.RowState u where
  functional := (Chains.BimCat.bimRowState (R.openedObj laws u.word)).functional
  hermitian a := (Chains.BimCat.bimRowState (R.openedObj laws u.word)).hermitian a
  positive Y f := (Chains.BimCat.bimRowState (R.openedObj laws u.word)).positive (R.openedObj laws Y.word) f
  faithful Y f hf := (Chains.BimCat.bimRowState (R.openedObj laws u.word)).faithful (R.openedObj laws Y.word) f hf

variable {laws} {w : List (Fin R.letters)} {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
  {X : R.OMap (w ++ w) (w ++ w)} {c : R.OMap [] w}

set_option hygiene false in
local notation "HW" => (⟨w⟩ : WordCat laws)

/-- **The separability projection cut by a central copy is the projection onto the copy**
(Lemma 15.17; `CopyCutData.c_centre`): for a central idempotent bimodule copy `c` on the projection of a host
with `U^* c = b s` and `s c = c`, when `osepW` fixes `c` and its reading `Z = sepMorW` is a self-adjoint
idempotent with the centre column `m^* (1 ⊗ Z) m = b⁻¹ e`, `Q osepW Q = b⁻¹ c c^*` for `Q = m (c ⊗ 1)`. -/
theorem centre_of_column (hL : OpenedHostLaws laws e mul unit) (hX : R.OBimod laws X) (hc : R.OBimod laws c)
    (hce : ocomp laws e c = c) (hidem : ocomp laws mul (otensor laws c c) = c)
    (hcen : ocomp laws mul (ocast R (List.append_nil w) rfl (otensor laws (oid laws w) c)) = copyCutO laws mul c)
    {s : R.Reg → L.K} (hs : R.IsCentral s) {b : ℕ} (hb : b ≠ 0)
    (hnorm : ocomp laws (oadj laws unit) c = (b : L.K) • ocut R s (oid laws [])) (hcut : ocut R s c = c)
    (hZ : ocomp laws (osepW laws mul unit X) c = c)
    (hZs : (wordDagger laws).adjoint (sepMorW (wordDagger laws) (wordRd laws mul) (wordRd laws unit) (wordRd laws X)) =
      sepMorW (wordDagger laws) (wordRd laws mul) (wordRd laws unit) (wordRd laws X))
    (hZZ : sepMorW (wordDagger laws) (wordRd laws mul) (wordRd laws unit) (wordRd laws X) ≫
        sepMorW (wordDagger laws) (wordRd laws mul) (wordRd laws unit) (wordRd laws X) =
      sepMorW (wordDagger laws) (wordRd laws mul) (wordRd laws unit) (wordRd laws X))
    (hcol : (wordDagger laws).adjoint (wordRd laws mul) ≫
        (HW ◁ sepMorW (wordDagger laws) (wordRd laws mul) (wordRd laws unit) (wordRd laws X)) ≫ wordRd laws mul =
      (((b : ℝ) : ℂ))⁻¹ • wordRd laws e) :
    ocomp laws (copyCutO laws mul c) (ocomp laws (osepW laws mul unit X) (copyCutO laws mul c)) =
      ((b : L.K))⁻¹ • ocomp laws c (oadj laws c) := by
  have he := hL.obimod_e
  have hm := hL.obimod_mul
  have hu := hL.obimod_unit
  have hZb := obimod_osepW hm hu hX
  have hQ := obimod_copyCutO hm hc
  have hca := obimod_oadj laws hc
  have hS0 := obimod_ocut hs (obimod_oid laws [])
  -- the laws of the host, read
  have hE2 := wordRd_idem_of_omap laws he hL.e_idem
  have hEa := wordRd_adj_of_omap laws he hL.e_adj
  have hmsupp := wordRd_mul_supp_of_omap laws he hm hL.e_mul hL.mul_ee
  have hUL := wordRd_unit_mul_of_omap laws he hm hu hL.e_idem hL.mul_ee hL.unit_mul
  have hUR := wordRd_mul_unit_of_omap laws he hm hu hL.e_idem hL.mul_ee hL.mul_unit
  have hF := wordRd_frobenius_of_omap laws he hm hL.e_idem hL.e_adj hL.mul_ee hL.frobenius
  have hA := wordRd_mul_assoc_of_omap laws he hm hL.e_idem hL.mul_ee hL.mul_assoc
  -- the copy cut, read
  have hPw := wordRd_copyCutO hm hc
  have hPs : (wordDagger laws).adjoint (Structure.mulByState (wordRd laws mul) (wordRd laws c)) =
      Structure.mulByState (wordRd laws mul) (wordRd laws c) := by
    rw [← hPw, ← wordRd_oadj laws hQ, oadj_copyCutO hL hc hce hidem hcen]
  have hcE : wordRd laws c ≫ wordRd laws e = wordRd laws c := by rw [← wordRd_ocomp laws hc he, hce]
  have hcc : (λ_ (𝟙_ (WordCat laws))).inv ≫ (wordRd laws c ⊗ₘ wordRd laws c) ≫ wordRd laws mul = wordRd laws c := by
    have hl : (λ_ (𝟙_ (WordCat laws))).inv = 𝟙 _ := leftUnitor_inv_word laws []
    have h := congrArg (wordRd laws) hidem
    rw [wordRd_ocomp laws (obimod_otensor hc hc) hm, wordRd_otensor laws hc hc] at h
    rw [hl, Category.id_comp]
    exact h
  have hPP := Structure.mulByState_idem hA hcc
  have hPe := Structure.mulByState_supp (c := wordRd laws c) hE2 hmsupp
  have hcent : (ρ_ HW).inv ≫ (HW ◁ wordRd laws c) ≫ wordRd laws mul =
      (λ_ HW).inv ≫ (wordRd laws c ▷ HW) ≫ wordRd laws mul := by
    have h := congrArg (wordRd laws) hcen
    rw [wordRd_ocomp laws (obimod_ocast (List.append_nil w) rfl (obimod_otensor (obimod_oid laws w) hc)) hm,
      wordRd_ocast_append_nil, wordRd_otensor laws (obimod_oid laws w) hc, wordRd_oid,
      MonoidalCategory.id_tensorHom, hPw] at h
    simpa only [Category.assoc, Structure.mulByState] using h
  have hPr' := Structure.mulByState_mul_right hA hcent
  have hPr : Structure.mulByState (wordRd laws mul) (wordRd laws c) ≫ (wordDagger laws).adjoint (wordRd laws mul) =
      (wordDagger laws).adjoint (wordRd laws mul) ≫ (HW ◁ Structure.mulByState (wordRd laws mul) (wordRd laws c)) := by
    have h := congrArg (wordDagger laws).adjoint hPr'
    rw [(wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_whiskerLeft,
      hPs] at h
    exact h.symm
  have hηP : wordRd laws unit ≫ Structure.mulByState (wordRd laws mul) (wordRd laws c) = wordRd laws c :=
    Structure.unit_mulByState hUR hcE
  -- the separability projection, read
  have hZr : wordRd laws c ≫ wordRd laws (osepW laws mul unit X) = wordRd laws c := by
    rw [← wordRd_ocomp laws hc hZb, hZ]
  have hsepW := wordRd_osepW hm hu hX
  have hZsr : (wordDagger laws).adjoint (wordRd laws (osepW laws mul unit X)) =
      wordRd laws (osepW laws mul unit X) := by
    rw [hsepW]
    exact hZs
  have hZZr : wordRd laws (osepW laws mul unit X) ≫ wordRd laws (osepW laws mul unit X) =
      wordRd laws (osepW laws mul unit X) := by
    rw [hsepW]
    exact hZZ
  have hemb : L.complexEmbedding ((b : L.K))⁻¹ = (((b : ℝ) : ℂ))⁻¹ := by
    rw [map_inv₀, map_natCast, Complex.ofReal_natCast]
  have hcolr : (wordDagger laws).adjoint (wordRd laws mul) ≫ (HW ◁ wordRd laws (osepW laws mul unit X)) ≫
      wordRd laws mul = (((b : ℝ) : ℂ))⁻¹ • wordRd laws e := by
    rw [hsepW]
    exact hcol
  -- the Gram of the copy and the cut by its support
  have hstar := star_of_central hL hc hce hidem hcen
  have hgram := (gram_of_star hc hm hu hstar hidem).trans hnorm
  have hnormr : (wordRd laws unit ≫ Structure.mulByState (wordRd laws mul) (wordRd laws c)) ≫
      (wordDagger laws).adjoint (wordRd laws unit ≫ Structure.mulByState (wordRd laws mul) (wordRd laws c)) =
      ((b : ℝ) : ℂ) • wordRd laws (ocut R s (oid laws [])) := by
    rw [hηP, ← wordRd_oadj laws hc, ← wordRd_ocomp laws hc hca, hgram,
      wordRd_smul laws _ hS0 (obimod_smul _ hS0), map_natCast, Complex.ofReal_natCast]
  have hoc : wordRd laws (ocut R s (oid laws [])) ≫ wordRd laws unit ≫
      Structure.mulByState (wordRd laws mul) (wordRd laws c) =
      wordRd laws unit ≫ Structure.mulByState (wordRd laws mul) (wordRd laws c) := by
    rw [hηP, ← wordRd_ocomp laws hS0 hc, ocomp_ocut_right laws hs _ _ hc.1 hc.2.1, ocomp_oid_right, hcut]
  have key := cutCentre_eq_of_column (wordRowState laws _) hE2 hEa hUL hUR hF
    (Nat.cast_ne_zero.mpr hb) hcolr hZsr hZZr hPs hPP hPe hPr (by rw [hηP, hZr]) hnormr hoc
  rw [hηP] at key
  refine wordRd_injective laws (obimod_ocomp hQ (obimod_ocomp hZb hQ))
    (obimod_smul _ (obimod_ocomp hc hca)) ?_
  rw [wordRd_ocomp laws (obimod_ocomp hZb hQ) hQ, wordRd_ocomp laws hQ hZb,
    wordRd_smul laws _ (obimod_ocomp hc hca) (obimod_smul _ (obimod_ocomp hc hca)), wordRd_ocomp laws hca hc,
    wordRd_oadj laws hc, hemb, hPw]
  simpa only [Category.assoc] using key

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
