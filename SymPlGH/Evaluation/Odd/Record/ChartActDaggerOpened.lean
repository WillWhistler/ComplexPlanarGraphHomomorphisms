module

public import SymPlGH.Evaluation.Odd.Record.StateOpChartDagger

/-!
# The dagger law of a chart action from an identity of opened maps (Lemma 15.17)

See Lemma 15.17.

For the action `a = rightActD ∘ (1_d ⊗ Φ)` of a host `H` on `d` through its chart and a projection `E` of `H` fixing
the chart:

* `RecordDatum.chartActO_ocomp_otensor`: `a ∘ (1_d ⊗ E) = rightActD ∘ (1_d ⊗ Φ E)`;
* `RecordDatum.chartActO_adjoint_of_oadj`: **the dagger law of `a` after `E` for the copairing `η μ*`**, in the word
  category (the premise `hA` of `oadj_stateOpO_of_chartAct`), from the identity of opened maps
  `a* = (a ⊗ E) ∘ (1_d ⊗ η μ*)` and `(E ⊗ E) ∘ η μ* = η μ*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  (D : MonoidalDagger C)

/-- **A dagger law with the projection on the second leg is the dagger law after the projection**: if
`(1 ⊗ e) A = A`, `γ (e ⊗ e) = γ` and `A* = ρ⁻¹ (1 ⊗ γ) α⁻¹ (A ⊗ e)`, then
`((1 ⊗ e) A)* = ρ⁻¹ (1 ⊗ γ) α⁻¹ (A ⊗ 1)`. -/
theorem actAdjoint_of_tensorProj {S H : C} (A : S ⊗ H ⟶ S) (e : H ⟶ H) (G : 𝟙_ C ⟶ H ⊗ H)
    (hdA : (S ◁ e) ≫ A = A) (hGe : G ≫ (e ⊗ₘ e) = G)
    (h : D.adjoint A = (ρ_ S).inv ≫ (S ◁ G) ≫ (α_ S H H).inv ≫ (A ⊗ₘ e)) :
    D.adjoint ((S ◁ e) ≫ A) = (ρ_ S).inv ≫ (S ◁ G) ≫ (α_ S H H).inv ≫ (A ▷ H) := by
  have n := MonoidalCategory.associator_inv_naturality (𝟙 S) e e
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom] at n
  have hT : A ⊗ₘ e = ((S ◁ e) ⊗ₘ e) ≫ (A ▷ H) := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, hdA, Category.comp_id]
  rw [hdA, h, hT, ← reassoc_of% n, ← MonoidalCategory.whiskerLeft_comp_assoc, hGe]

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The chart action after a map of the host is the chart action of the composite chart.** -/
theorem chartActO_ocomp_otensor {d : Fin R.letters} (hdd : R.dual (R.dual d) = d) {H H' : List (Fin R.letters)}
    {Φ : R.OMap H [R.dual d, d]} (hΦ : R.OBimod laws Φ) (E : R.OMap H' H) :
    ocomp laws (chartActO laws d hdd Φ) (otensor laws (oid laws [d]) E) = chartActO laws d hdd (ocomp laws Φ E) := by
  unfold chartActO
  rw [← ocomp_assoc, otensor_ocomp_obimod laws (oid laws [d]) Φ (oid laws [d]) E (obimod_oid laws [d]) hΦ,
    ocomp_oid_right]

/-- **The dagger law of the chart action after a projection, from an identity of opened maps** (Lemma 15.17). -/
theorem chartActO_adjoint_of_oadj {d : Fin R.letters} (hdd : R.dual (R.dual d) = d) {H : List (Fin R.letters)}
    {Φ : R.OMap H [R.dual d, d]} (hΦ : R.OBimod laws Φ) {E : R.OMap H H} (hEb : R.OBimod laws E)
    {μ : R.OMap (H ++ H) H} (hμ : R.OBimod laws μ) {η : R.OMap [] H} (hη : R.OBimod laws η)
    (hΦE : ocomp laws Φ E = Φ)
    (hγE : ocomp laws (otensor laws E E) (ocomp laws (oadj laws μ) η) = ocomp laws (oadj laws μ) η)
    (h : oadj laws (chartActO laws d hdd Φ) =
      ocomp laws (u := [d]) (v := ([d] ++ H) ++ H) (otensor laws (chartActO laws d hdd Φ) E)
        (otensor laws (oid laws [d]) (ocomp laws (oadj laws μ) η))) :
    (wordDagger laws).adjoint (((⟨[d]⟩ : WordCat laws) ◁ wordRd laws E) ≫
        wordRd laws (chartActO laws d hdd Φ)) =
      (ρ_ (⟨[d]⟩ : WordCat laws)).inv ≫
        ((⟨[d]⟩ : WordCat laws) ◁ (wordRd laws η ≫ (wordDagger laws).adjoint (wordRd laws μ))) ≫
        (α_ (⟨[d]⟩ : WordCat laws) ⟨H⟩ ⟨H⟩).inv ≫ (wordRd laws (chartActO laws d hdd Φ) ▷ (⟨H⟩ : WordCat laws)) := by
  have hA := obimod_chartActO (laws := laws) hdd hΦ
  have hγ : R.OBimod laws (ocomp laws (oadj laws μ) η) := obimod_ocomp (obimod_oadj laws hμ) hη
  have hoE : R.OBimod laws (otensor laws (oid laws [d]) E) := obimod_otensor (obimod_oid laws _) hEb
  -- the action after `E` is the action
  have hdA : ((⟨[d]⟩ : WordCat laws) ◁ wordRd laws E) ≫ wordRd laws (chartActO laws d hdd Φ) =
      wordRd laws (chartActO laws d hdd Φ) := by
    rw [← wordRd_otensor_oid_left laws [d] hEb, ← wordRd_ocomp laws hoE hA, chartActO_ocomp_otensor hdd hΦ E, hΦE]
  have wγ : wordRd laws (ocomp laws (oadj laws μ) η) =
      wordRd laws η ≫ (wordDagger laws).adjoint (wordRd laws μ) := by
    rw [wordRd_ocomp laws hη (obimod_oadj laws hμ), wordRd_oadj laws hμ]
  have hGe : wordRd laws (ocomp laws (oadj laws μ) η) ≫ (wordRd laws E ⊗ₘ wordRd laws E) =
      wordRd laws (ocomp laws (oadj laws μ) η) := by
    rw [← wordRd_otensor laws hEb hEb, ← wordRd_ocomp laws hγ (obimod_otensor hEb hEb), hγE]
  have hR0 : (wordDagger laws).adjoint (wordRd laws (chartActO laws d hdd Φ)) =
      @CategoryStruct.comp (WordCat laws) _ ⟨[d]⟩ ⟨([d] ++ H) ++ H⟩ ⟨[d] ++ H⟩
        (wordRd laws (otensor laws (oid laws [d]) (ocomp laws (oadj laws μ) η)))
        (wordRd laws (otensor laws (chartActO laws d hdd Φ) E)) := by
    have hT1 : R.OBimod laws (otensor laws (oid laws [d]) (ocomp laws (oadj laws μ) η)) :=
      obimod_otensor (obimod_oid laws _) hγ
    have hT2 : R.OBimod laws (otensor laws (chartActO laws d hdd Φ) E) := obimod_otensor hA hEb
    rw [← wordRd_oadj laws hA, h]
    exact wordRd_ocomp laws hT1 hT2
  have hρ : (ρ_ (⟨[d]⟩ : WordCat laws)).inv = 𝟙 _ :=
    (eqToHom_word_nil_right laws [d] rfl).symm.trans (eqToHom_refl _ _)
  have hα : (α_ (⟨[d]⟩ : WordCat laws) ⟨H⟩ ⟨H⟩).inv = 𝟙 _ := by
    rw [← eqToHom_word_assoc_symm laws [d] H H rfl]; exact eqToHom_refl _ _
  have hR : (wordDagger laws).adjoint (wordRd laws (chartActO laws d hdd Φ)) =
      (ρ_ (⟨[d]⟩ : WordCat laws)).inv ≫
        ((⟨[d]⟩ : WordCat laws) ◁ wordRd laws (ocomp laws (oadj laws μ) η)) ≫
        (α_ (⟨[d]⟩ : WordCat laws) ⟨H⟩ ⟨H⟩).inv ≫ (wordRd laws (chartActO laws d hdd Φ) ⊗ₘ wordRd laws E) := by
    rw [hR0, hρ, hα, wordRd_otensor_oid_left laws [d] hγ, wordRd_otensor laws hA hEb]
    erw [Category.id_comp, Category.id_comp]
  rw [wγ.symm]
  exact Structure.actAdjoint_of_tensorProj (wordDagger laws) _ _ _ hdA hGe hR

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
