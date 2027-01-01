module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutGram
public import SymPlGH.Evaluation.Odd.Record.VacuumCutForms
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeChartLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# A central idempotent copy is fixed by the involution (Lemma 15.17, `CopyCutData.c_star`)

Lemma 15.17 (the lifted block units `p̂_i`: central self-adjoint idempotents of the vacuum),
Section 13 (the involution `x ↦ (x^* ⊗ 1) m^* η` of a special dagger Frobenius algebra).

For a dagger Frobenius algebra on `H` with projection `E`, product `M` and unit `U`, and a state `c`:

* `Structure.mulByState_involution`: the multiplication by the image `c^♯ = U M^* (c^* ⊗ 1) λ` of `c` under the
  involution is the adjoint of the multiplication by `c` (the Frobenius law and the unit law);
* `Structure.mulByState_comm`, `Structure.mulByState_normal`: the multiplication by a central state commutes with the
  multiplication by every state, so it commutes with its adjoint.

For opened maps of a word:

* `RecordDatum.oadj_eq_of_normal_idem`: an idempotent bimodule map commuting with its adjoint is self-adjoint, by the
  positivity of the Gram of `Q - Q^* Q`;
* `RecordDatum.star_of_central`: a central idempotent bimodule state on the projection of a host of opened maps is
  fixed by the involution (`CopyCutData.c_star`): its copy cut `m (c ⊗ 1)` is a normal idempotent, hence self-adjoint,
  and `U^* m (c ⊗ 1)` is then the adjoint of `m (c ⊗ U) = c`;
* `RecordDatum.sstar_of_central`: its support is then self-adjoint (`CopyCutData.s_star`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}
  {H : C} {E : H ⟶ H} {M : H ⊗ H ⟶ H} {U : 𝟙_ C ⟶ H} {c : 𝟙_ C ⟶ H}

/-- **The multiplication by the involution of a state is the adjoint of the multiplication by the state**:
`λ⁻¹ ((U M^* (c^* ⊗ 1) λ) ⊗ 1) M = M^* (c^* ⊗ 1) λ`, by the Frobenius law and the unit law. -/
theorem mulByState_involution (he : E ≫ E = E) (hea : D.adjoint E = E) (hm : (E ⊗ₘ E) ≫ M ≫ E = M)
    (hum : (λ_ H).inv ≫ (U ▷ H) ≫ M = E)
    (hfrob : (H ◁ D.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H) = M ≫ D.adjoint M) :
    mulByState M (U ≫ D.adjoint M ≫ (D.adjoint c ▷ H) ≫ (λ_ H).hom) = D.adjoint (mulByState M c) := by
  rw [adjoint_mulByState]
  have hEM : E ≫ D.adjoint M = D.adjoint M := by
    rw [← hea, ← D.adjoint_comp, mul_E_of he hm]
  calc mulByState M (U ≫ D.adjoint M ≫ (D.adjoint c ▷ H) ≫ (λ_ H).hom)
      = (λ_ H).inv ≫ (U ▷ H) ≫ (D.adjoint M ▷ H) ≫ (((D.adjoint c ▷ H) ▷ H) ≫ ((λ_ H).hom ▷ H) ≫ M) := by
        unfold mulByState
        simp only [comp_whiskerRight, Category.assoc]
    _ = ((λ_ H).inv ≫ (U ▷ H) ≫ M) ≫ D.adjoint M ≫ (D.adjoint c ▷ H) ≫ (λ_ H).hom := by
        rw [whiskerRight_costate_mul, ← Category.assoc (D.adjoint M ▷ H), ← Category.assoc (D.adjoint M ▷ H ≫ _),
          Category.assoc (D.adjoint M ▷ H), frobenius_adjoint_mirror hfrob]
        simp only [Category.assoc]
    _ = D.adjoint M ≫ (D.adjoint c ▷ H) ≫ (λ_ H).hom := by
        rw [hum, ← Category.assoc, hEM]

/-- **The multiplication by a central state commutes with the multiplication by every state**: `c (y x) = y (c x)`. -/
theorem mulByState_comm (hassoc : (M ▷ H) ≫ M = (α_ H H H).hom ≫ (H ◁ M) ≫ M)
    (hcent : (ρ_ H).inv ≫ (H ◁ c) ≫ M = (λ_ H).inv ≫ (c ▷ H) ≫ M) (y : 𝟙_ C ⟶ H) :
    mulByState M y ≫ mulByState M c = mulByState M c ≫ mulByState M y := by
  show ((λ_ H).inv ≫ (y ▷ H) ≫ M) ≫ mulByState M c = _
  rw [Category.assoc, Category.assoc, ← mulByState_mul_right hassoc hcent, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]
  rfl

/-- **The multiplication by a central state commutes with its adjoint.** -/
theorem mulByState_normal (he : E ≫ E = E) (hea : D.adjoint E = E) (hm : (E ⊗ₘ E) ≫ M ≫ E = M)
    (hum : (λ_ H).inv ≫ (U ▷ H) ≫ M = E)
    (hfrob : (H ◁ D.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H) = M ≫ D.adjoint M)
    (hassoc : (M ▷ H) ≫ M = (α_ H H H).hom ≫ (H ◁ M) ≫ M)
    (hcent : (ρ_ H).inv ≫ (H ◁ c) ≫ M = (λ_ H).inv ≫ (c ▷ H) ≫ M) :
    mulByState M c ≫ D.adjoint (mulByState M c) = D.adjoint (mulByState M c) ≫ mulByState M c := by
  rw [← mulByState_involution (U := U) he hea hm hum hfrob]
  exact (mulByState_comm hassoc hcent _).symm

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **An idempotent bimodule map commuting with its adjoint is self-adjoint**: with `A = Q^* Q`, the Gram of
`Q - A` is `A - A - A + A = 0`, so `Q = A`, which is self-adjoint. -/
theorem oadj_eq_of_normal_idem {w : List (Fin R.letters)} {Q : R.OMap w w} (hQ : R.OBimod laws Q)
    (h1 : ocomp laws Q Q = Q) (h2 : ocomp laws (oadj laws Q) Q = ocomp laws Q (oadj laws Q)) :
    oadj laws Q = Q := by
  have hQa : ocomp laws (oadj laws Q) (oadj laws Q) = oadj laws Q := by
    rw [← oadj_ocomp, h1]
  have hA : oadj laws (ocomp laws (oadj laws Q) Q) = ocomp laws (oadj laws Q) Q := by
    rw [oadj_ocomp, oadj_oadj laws Q hQ.1]
  have k1 : ocomp laws (oadj laws Q) (ocomp laws (oadj laws Q) Q) = ocomp laws (oadj laws Q) Q := by
    rw [ocomp_assoc, hQa]
  have k2 : ocomp laws (ocomp laws (oadj laws Q) Q) Q = ocomp laws (oadj laws Q) Q := by
    rw [← ocomp_assoc, h1]
  have k3 : ocomp laws (ocomp laws (oadj laws Q) Q) (ocomp laws (oadj laws Q) Q) = ocomp laws (oadj laws Q) Q := by
    rw [show ocomp laws (ocomp laws (oadj laws Q) Q) (ocomp laws (oadj laws Q) Q) =
        ocomp laws (ocomp laws (oadj laws Q) Q) (ocomp laws Q (oadj laws Q)) by rw [← h2],
      ← ocomp_assoc, ocomp_assoc laws Q Q (oadj laws Q), h1, ← h2, k1]
  have hT : R.LeftLinear (Q - ocomp laws (oadj laws Q) Q) := fun x => by
    rw [Matrix.sub_mul, Matrix.mul_sub, hQ.1 x, (obimod_ocomp (obimod_oadj laws hQ) hQ).1 x]
  have hG : ocomp laws (oadj laws (Q - ocomp laws (oadj laws Q) Q)) (Q - ocomp laws (oadj laws Q) Q) = 0 := by
    rw [oadj_sub', hA, ocomp_sub_left', ocomp_sub_right', ocomp_sub_right', k1, k2, k3]
    simp only [sub_self]
  have hQA := sub_eq_zero.mp (eq_zero_of_oadj_ocomp_eq_zero hT hG)
  rw [hQA, hA]

variable {w : List (Fin R.letters)} {e : R.OMap w w} {mul : R.OMap (w ++ w) w} {unit : R.OMap [] w}
  {c : R.OMap [] w}

/-- **A central idempotent bimodule state on the projection of a host is fixed by the involution**
(`CopyCutData.c_star`, Lemma 15.17): `(c^* ⊗ 1) m^* η = c`. -/
theorem star_of_central (hL : OpenedHostLaws laws e mul unit) (hc : R.OBimod laws c)
    (hce : ocomp laws e c = c) (hidem : ocomp laws mul (otensor laws c c) = c)
    (hcen : ocomp laws mul (ocast R (List.append_nil w) rfl (otensor laws (oid laws w) c)) = copyCutO laws mul c) :
    ocomp laws (otensor laws (oadj laws c) (oid laws w)) (ocomp laws (oadj laws mul) unit) = c := by
  have he := hL.obimod_e
  have hm := hL.obimod_mul
  have hu := hL.obimod_unit
  have hassoc := wordRd_mul_assoc_of_omap laws he hm hL.e_idem hL.mul_ee hL.mul_assoc
  have hcc : (λ_ (𝟙_ (WordCat laws))).inv ≫ (wordRd laws c ⊗ₘ wordRd laws c) ≫ wordRd laws mul = wordRd laws c := by
    rw [← wordRd_otensor laws hc hc, ← wordRd_ocomp laws (obimod_otensor hc hc) hm, hidem]
    exact leftUnitor_inv_comp_word laws [] _
  have hcent : (ρ_ (⟨w⟩ : WordCat laws)).inv ≫ ((⟨w⟩ : WordCat laws) ◁ wordRd laws c) ≫ wordRd laws mul =
      (λ_ (⟨w⟩ : WordCat laws)).inv ≫ (wordRd laws c ▷ (⟨w⟩ : WordCat laws)) ≫ wordRd laws mul := by
    have h1 := obimod_otensor (obimod_oid laws w) hc
    have h := congrArg (wordRd laws) hcen
    rw [wordRd_ocomp laws (obimod_ocast (List.append_nil w) rfl h1) hm, wordRd_ocast_append_nil,
      wordRd_otensor laws (obimod_oid laws w) hc, wordRd_oid, MonoidalCategory.id_tensorHom,
      wordRd_copyCutO hm hc] at h
    simpa only [Category.assoc, mulByState] using h
  have hE := wordRd_idem_of_omap laws he hL.e_idem
  have hEa := wordRd_adj_of_omap laws he hL.e_adj
  have hms := wordRd_mul_supp_of_omap laws he hm hL.e_mul hL.mul_ee
  have hum := wordRd_unit_mul_of_omap laws he hm hu hL.e_idem hL.mul_ee hL.unit_mul
  have hmu := wordRd_mul_unit_of_omap laws he hm hu hL.e_idem hL.mul_ee hL.mul_unit
  have hfrob := wordRd_frobenius_of_omap laws he hm hL.e_idem hL.e_adj hL.mul_ee hL.frobenius
  have hcE : wordRd laws c ≫ wordRd laws e = wordRd laws c := by
    rw [← wordRd_ocomp laws hc he, hce]
  have hQ := obimod_copyCutO hm hc
  have hQa := obimod_oadj laws hQ
  have h1 : ocomp laws (copyCutO laws mul c) (copyCutO laws mul c) = copyCutO laws mul c := by
    refine wordRd_injective laws (obimod_ocomp hQ hQ) hQ ?_
    rw [wordRd_ocomp laws hQ hQ, wordRd_copyCutO hm hc]
    exact mulByState_idem hassoc hcc
  have h2 : ocomp laws (oadj laws (copyCutO laws mul c)) (copyCutO laws mul c) =
      ocomp laws (copyCutO laws mul c) (oadj laws (copyCutO laws mul c)) := by
    refine wordRd_injective laws (obimod_ocomp hQa hQ) (obimod_ocomp hQ hQa) ?_
    rw [wordRd_ocomp laws hQ hQa, wordRd_ocomp laws hQa hQ, wordRd_oadj laws hQ, wordRd_copyCutO hm hc]
    exact mulByState_normal hE hEa hms hum hfrob hassoc hcent
  have hsa := oadj_eq_of_normal_idem hQ h1 h2
  have key : wordRd laws unit ≫ (wordDagger laws).adjoint (wordRd laws mul) ≫
      ((wordDagger laws).adjoint (wordRd laws c) ▷ (⟨w⟩ : WordCat laws)) ≫ (λ_ (⟨w⟩ : WordCat laws)).hom =
        wordRd laws c := by
    rw [← adjoint_mulByState, ← wordRd_copyCutO hm hc, ← wordRd_oadj laws hQ, hsa, wordRd_copyCutO hm hc]
    exact unit_mulByState hmu hcE
  have hL1 := obimod_ocomp (obimod_oadj laws hm) hu
  have hL2 := obimod_otensor (obimod_oadj laws hc) (obimod_oid laws w)
  refine wordRd_injective laws (obimod_ocomp hL2 hL1) hc ?_
  rw [wordRd_ocomp laws hL1 hL2, wordRd_ocomp laws hu (obimod_oadj laws hm), wordRd_oadj laws hm,
    wordRd_otensor laws (obimod_oadj laws hc) (obimod_oid laws w), wordRd_oadj laws hc, wordRd_oid,
    MonoidalCategory.tensorHom_id]
  rw [leftUnitor_hom_word] at key
  erw [Category.comp_id] at key
  simpa only [Category.assoc] using key

/-- **The support of a central idempotent copy is self-adjoint** (`CopyCutData.s_star`): the Gram of the copy is
`U^* c = b s`. -/
theorem sstar_of_central {s : R.Reg → L.K} {b : ℕ} (hb : (b : L.K) ≠ 0) (hs : R.IsCentral s)
    (hL : OpenedHostLaws laws e mul unit) (hc : R.OBimod laws c)
    (hce : ocomp laws e c = c) (hidem : ocomp laws mul (otensor laws c c) = c)
    (hcen : ocomp laws mul (ocast R (List.append_nil w) rfl (otensor laws (oid laws w) c)) = copyCutO laws mul c)
    (hnorm : ocomp laws (oadj laws unit) c = (b : L.K) • ocut R s (oid laws [])) : R.star s = s :=
  star_of_gram hb hs hc.1 ((gram_of_star hc hL.obimod_mul hL.obimod_unit
    (star_of_central hL hc hce hidem hcen) hidem).trans hnorm)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
