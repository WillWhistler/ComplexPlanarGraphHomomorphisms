module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportInverse

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram of a centre copy and its support (Lemma 15.17)

Lemma 15.17 (the block facts `η Q η^* = d_B s_i` and `Q Z Q = d_B⁻¹ (ηQ)^*(ηQ)`: the support of
a copy is read from its squared norm).

For a state `c` of a dagger algebra on `H` with product `M` and unit `U`:

* `Structure.adjoint_state_of_star`: when `c` is fixed by the involution of the Frobenius algebra
  (`U M^* (c^* ⊗ 1) λ = c`), its adjoint is the multiplication by `c` followed by `U^*`;
* `Structure.state_gram`: when moreover `c` is idempotent, its Gram `c c^*` is `c U^*`.

For opened maps of a word, with the laws of a centre copy `c` (bimodule, fixed by the involution, idempotent) and
`U^* c = b s` for a central `s` (`CopyCutData.c_norm`):

* `RecordDatum.gram_of_star`: the Gram `c^* c` is `U^* c`;
* `RecordDatum.star_of_gram`: the support is self-adjoint (`CopyCutData.s_star`);
* `RecordDatum.cut_of_gram`, `RecordDatum.idem_of_cut`: the support is idempotent (`CopyCutData.s_idem`) exactly when
  it cuts the copy (`CopyCutData.c_cut`), by the positivity of the Gram.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}
  {H : C} {M : H ⊗ H ⟶ H} {U : 𝟙_ C ⟶ H} {c : 𝟙_ C ⟶ H}

/-- **The adjoint of a state fixed by the involution** is the multiplication by the state followed by the adjoint of
the unit. -/
theorem adjoint_state_of_star (hstar : U ≫ D.adjoint M ≫ (D.adjoint c ▷ H) ≫ (λ_ H).hom = c) :
    D.adjoint c = mulByState M c ≫ D.adjoint U := by
  rw [← adjoint_mulByState] at hstar
  conv_lhs => rw [← hstar]
  rw [D.adjoint_comp, D.adjoint_adjoint]

/-- **The Gram of an idempotent state fixed by the involution** is the state followed by the adjoint of the unit. -/
theorem state_gram (hstar : U ≫ D.adjoint M ≫ (D.adjoint c ▷ H) ≫ (λ_ H).hom = c)
    (hcc : (λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ c) ≫ M = c) : c ≫ D.adjoint c = c ≫ D.adjoint U := by
  rw [adjoint_state_of_star hstar, ← Category.assoc, state_mulByState, hcc]

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {w : List (Fin R.letters)} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w} {c : R.OMap [] w}

variable (laws) in
/-- The reading of the star law. -/
theorem rd_star_of (hc : R.OBimod laws c) (hm : R.OBimod laws mul) (hu : R.OBimod laws unit)
    (hstar : ocomp laws (otensor laws (oadj laws c) (oid laws w)) (ocomp laws (oadj laws mul) unit) = c) :
    wordRd laws unit ≫ (wordDagger laws).adjoint (wordRd laws mul) ≫
      ((wordDagger laws).adjoint (wordRd laws c) ▷ (⟨w⟩ : WordCat laws)) ≫ (λ_ (⟨w⟩ : WordCat laws)).hom =
        wordRd laws c := by
  have h := congrArg (wordRd laws) hstar
  rw [wordRd_ocomp laws (obimod_ocomp (obimod_oadj laws hm) hu)
      (obimod_otensor (obimod_oadj laws hc) (obimod_oid laws w)),
    wordRd_ocomp laws hu (obimod_oadj laws hm), wordRd_oadj laws hm,
    wordRd_otensor laws (obimod_oadj laws hc) (obimod_oid laws w), wordRd_oadj laws hc,
    wordRd_oid, MonoidalCategory.tensorHom_id] at h
  rw [leftUnitor_hom_word]
  erw [Category.comp_id]
  simpa only [Category.assoc] using h

/-- **The Gram of a centre copy** fixed by the involution and idempotent is `U^* c`. -/
theorem gram_of_star (hc : R.OBimod laws c) (hm : R.OBimod laws mul) (hu : R.OBimod laws unit)
    (hstar : ocomp laws (otensor laws (oadj laws c) (oid laws w)) (ocomp laws (oadj laws mul) unit) = c)
    (hidem : ocomp laws mul (otensor laws c c) = c) :
    ocomp laws (oadj laws c) c = ocomp laws (oadj laws unit) c := by
  refine wordRd_injective laws (obimod_ocomp (obimod_oadj laws hc) hc) (obimod_ocomp (obimod_oadj laws hu) hc) ?_
  have hcc : (λ_ (𝟙_ (WordCat laws))).inv ≫ (wordRd laws c ⊗ₘ wordRd laws c) ≫ wordRd laws mul = wordRd laws c := by
    rw [← wordRd_otensor laws hc hc, ← wordRd_ocomp laws (obimod_otensor hc hc) hm, hidem]
    exact leftUnitor_inv_comp_word laws [] _
  rw [wordRd_ocomp laws hc (obimod_oadj laws hc), wordRd_ocomp laws hc (obimod_oadj laws hu), wordRd_oadj laws hc,
    wordRd_oadj laws hu]
  exact state_gram (rd_star_of laws hc hm hu hstar) hcc

/-- **The support of a centre copy is self-adjoint** (`CopyCutData.s_star`): the Gram is self-adjoint. -/
theorem star_of_gram {s : R.Reg → L.K} {b : ℕ} (hb : (b : L.K) ≠ 0) (hs : R.IsCentral s) (hc : R.LeftLinear c)
    (hgram : ocomp laws (oadj laws c) c = (b : L.K) • ocut R s (oid laws [])) : R.star s = s := by
  have h := congrArg (oadj laws) hgram
  rw [oadj_ocomp, oadj_oadj laws c hc, hgram, oadj_smul, map_natCast,
    oadj_ocut laws hs _ (obimod_oid laws []).2.1] at h
  replace h := h.symm
  have h' := smul_right_injective _ hb h
  rw [show oadj laws (oid laws []) = oid laws [] from oadj_oid []] at h'
  exact ocut_oid_nil_injective h'

/-- **An idempotent support cuts the copy** (`CopyCutData.c_cut` from `CopyCutData.s_idem`), by the positivity of the
Gram. -/
theorem cut_of_gram {s : R.Reg → L.K} {b : ℕ} (hs : R.IsCentral s) (hss : R.star s = s) (hc : R.OBimod laws c)
    (hgram : ocomp laws (oadj laws c) c = (b : L.K) • ocut R s (oid laws [])) (hidem : R.prod s s = s) :
    ocut R s c = c := by
  have hcs : ocut R ((b : L.K) • s) (oid laws []) = (b : L.K) • ocut R s (oid laws []) := by
    ext p q
    simp only [ocut, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, leftMul_smul, Finset.mul_sum, mul_assoc]
  refine ocut_eq_self_of_gram hc hs hss (z' := (b : L.K) • s) ?_ ?_
  · rw [hgram, hcs]
  · rw [R.prod_smul_right, hidem]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
