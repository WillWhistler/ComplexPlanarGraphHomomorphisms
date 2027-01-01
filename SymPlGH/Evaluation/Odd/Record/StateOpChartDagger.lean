module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyTurnedCommute
public import SymPlGH.Evaluation.Odd.Structure.ChartActDagger
public import SymPlGH.Evaluation.Odd.Chains.EndRightActDagger
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The operator of a carried copy through a dagger chart action is self-adjoint (Lemma 15.17)

Lemma 15.17 (the involution of the
special dagger Frobenius algebra of the host), Lemma 15.17 (`κ(j_i ⊗ x) = x p_i`: the chart of a copy is read as an
operator on the letter).

Let `X : S ⊗ H → S` be an action whose adjoint after a projection `e` inserts the copairing `η μ*` of `H` and acts
on its first leg. A state `g` of `H` fixed by `e` and fixed by the involution `x ↦ (1 ⊗ x*) μ* η` gives the
self-adjoint operator `(1 ⊗ g) X` of `S`:

* `Structure.copairing_right_star`: a state central for `μ` and fixed by the involution `x ↦ (x* ⊗ 1) μ* η` is fixed
  by `x ↦ (1 ⊗ x*) μ* η`;
* `Structure.stateAct_adjoint_of_star`: **the operator `(1 ⊗ g) X` is self-adjoint**;
* `RecordDatum.stateOpO_ocomp_eq_chartActO`: the operator of the chart `Φ c` of a state is the chart action of the host
  after `1_d ⊗ c`;
* `RecordDatum.oadj_stateOpO_of_chartAct`: **the operator of `Φ c` is self-adjoint** when the chart action after the
  projection `E` is a dagger action for the copairing `η μ*`, and `c` lies under `E`, is central for `μ` and fixed by
  the involution of the host (the laws `c_e`, `c_central`, `c_star` of a centre copy).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  (D : MonoidalDagger C)

/-- **A central state fixed by the left involution is fixed by the right involution**: from
`(1 ⊗ g) μ = (g ⊗ 1) μ` and `(g* ⊗ 1) μ* η = g`, `(1 ⊗ g*) μ* η = g`. -/
theorem copairing_right_star {H : C} (m : H ⊗ H ⟶ H) (η : 𝟙_ C ⟶ H) (g : 𝟙_ C ⟶ H)
    (hcen : (ρ_ H).inv ≫ (H ◁ g) ≫ m = (λ_ H).inv ≫ (g ▷ H) ≫ m)
    (hstar : (η ≫ D.adjoint m) ≫ (D.adjoint g ▷ H) ≫ (λ_ H).hom = g) :
    (η ≫ D.adjoint m) ≫ (H ◁ D.adjoint g) ≫ (ρ_ H).hom = g := by
  have e1 : D.adjoint ((η ≫ D.adjoint m) ≫ (H ◁ D.adjoint g) ≫ (ρ_ H).hom) =
      ((ρ_ H).inv ≫ (H ◁ g) ≫ m) ≫ D.adjoint η := by
    simp only [D.adjoint_comp, D.adjoint_whiskerLeft, D.adjoint_adjoint, D.adjoint_rightUnitor, Category.assoc]
  have e2 : D.adjoint ((η ≫ D.adjoint m) ≫ (D.adjoint g ▷ H) ≫ (λ_ H).hom) =
      ((λ_ H).inv ≫ (g ▷ H) ≫ m) ≫ D.adjoint η := by
    simp only [D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_adjoint, D.adjoint_leftUnitor, Category.assoc]
  calc (η ≫ D.adjoint m) ≫ (H ◁ D.adjoint g) ≫ (ρ_ H).hom
      = D.adjoint (D.adjoint ((η ≫ D.adjoint m) ≫ (H ◁ D.adjoint g) ≫ (ρ_ H).hom)) := (D.adjoint_adjoint _).symm
    _ = D.adjoint (D.adjoint ((η ≫ D.adjoint m) ≫ (D.adjoint g ▷ H) ≫ (λ_ H).hom)) := by rw [e1, e2, hcen]
    _ = g := by rw [D.adjoint_adjoint, hstar]

/-- **The operator of a state fixed by the involution through a dagger action is self-adjoint** (Lemma 15.17): if the
adjoint of `(1 ⊗ e) X` inserts the copairing `η μ*` and acts by `X`, a state `g` with `g e = g` and
`(1 ⊗ g*) μ* η = g` gives `((1 ⊗ g) X)* = (1 ⊗ g) X`. -/
theorem stateAct_adjoint_of_star {S H : C} (X : S ⊗ H ⟶ S) (e : H ⟶ H) (m : H ⊗ H ⟶ H) (η : 𝟙_ C ⟶ H)
    (hA : D.adjoint ((S ◁ e) ≫ X) = (ρ_ S).inv ≫ (S ◁ (η ≫ D.adjoint m)) ≫ (α_ S H H).inv ≫ (X ▷ H))
    (g : 𝟙_ C ⟶ H) (hg : g ≫ e = g) (hstar : (η ≫ D.adjoint m) ≫ (H ◁ D.adjoint g) ≫ (ρ_ H).hom = g) :
    D.adjoint ((ρ_ S).inv ≫ (S ◁ g) ≫ X) = (ρ_ S).inv ≫ (S ◁ g) ≫ X := by
  have h1 : (ρ_ S).inv ≫ (S ◁ g) ≫ (S ◁ e) ≫ X = (ρ_ S).inv ≫ (S ◁ g) ≫ X := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hg]
  have hρ : D.adjoint (ρ_ S).inv = (ρ_ S).hom := by rw [← D.adjoint_rightUnitor, D.adjoint_adjoint]
  calc D.adjoint ((ρ_ S).inv ≫ (S ◁ g) ≫ X)
      = D.adjoint ((ρ_ S).inv ≫ (S ◁ g) ≫ (S ◁ e) ≫ X) := by rw [h1]
    _ = (ρ_ S).inv ≫ (S ◁ (η ≫ D.adjoint m)) ≫ (α_ S H H).inv ≫ (X ▷ H) ≫ (S ◁ D.adjoint g) ≫ (ρ_ S).hom := by
        rw [D.adjoint_comp, D.adjoint_comp, hA, D.adjoint_whiskerLeft, hρ]
        simp only [Category.assoc]
    _ = (ρ_ S).inv ≫ (S ◁ (η ≫ D.adjoint m)) ≫ (α_ S H H).inv ≫ ((S ⊗ H) ◁ D.adjoint g) ≫
          (X ▷ 𝟙_ C) ≫ (ρ_ S).hom := by
        rw [← whisker_exchange_assoc]
    _ = (ρ_ S).inv ≫ (S ◁ ((η ≫ D.adjoint m) ≫ (H ◁ D.adjoint g) ≫ (ρ_ H).hom)) ≫ X := by
        rw [rightUnitor_naturality]
        monoidal
    _ = (ρ_ S).inv ≫ (S ◁ g) ≫ X := by rw [hstar]

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The operator of the chart of a state is the chart action after the state.** -/
theorem stateOpO_ocomp_eq_chartActO {d : Fin R.letters} (hdd : R.dual (R.dual d) = d) {H : List (Fin R.letters)}
    {Φ : R.OMap H [R.dual d, d]} (hΦ : R.OBimod laws Φ) (c : R.OMap [] H) :
    stateOpO laws d hdd (ocomp laws Φ c) =
      ocomp laws (chartActO laws d hdd Φ) (otensor laws (oid laws [d]) c) := by
  unfold chartActO stateOpO
  rw [← ocomp_assoc, otensor_ocomp_obimod laws (oid laws [d]) Φ (oid laws [d]) c (obimod_oid laws [d]) hΦ,
    ocomp_oid_right]

/-- **The operator of the chart of a centre copy through a dagger chart action is self-adjoint**
(Lemma 15.17): if the chart action after the projection `E` inserts the copairing `η μ*` (`chartActO_adjoint_vac`)
and the state `c` lies under `E`, is central for `μ` and is fixed by the involution `x ↦ (x* ⊗ 1) μ* η`, then
`(stateOpO (Φ c))† = stateOpO (Φ c)`. -/
theorem oadj_stateOpO_of_chartAct {d : Fin R.letters} (hdd : R.dual (R.dual d) = d) {H : List (Fin R.letters)}
    {Φ : R.OMap H [R.dual d, d]} (hΦ : R.OBimod laws Φ) {E : R.OMap H H} (hEb : R.OBimod laws E)
    {μ : R.OMap (H ++ H) H} (hμ : R.OBimod laws μ) {η : R.OMap [] H} (hη : R.OBimod laws η)
    (hA : (wordDagger laws).adjoint (((⟨[d]⟩ : WordCat laws) ◁ wordRd laws E) ≫
        wordRd laws (chartActO laws d hdd Φ)) =
      (ρ_ (⟨[d]⟩ : WordCat laws)).inv ≫
        ((⟨[d]⟩ : WordCat laws) ◁ (wordRd laws η ≫ (wordDagger laws).adjoint (wordRd laws μ))) ≫
        (α_ (⟨[d]⟩ : WordCat laws) ⟨H⟩ ⟨H⟩).inv ≫ (wordRd laws (chartActO laws d hdd Φ) ▷ (⟨H⟩ : WordCat laws)))
    {c : R.OMap [] H} (hc : R.OBimod laws c) (hcE : ocomp laws E c = c)
    (hcen : ocomp laws μ (ocast R (List.append_nil H) rfl (otensor laws (oid laws H) c)) = copyCutO laws μ c)
    (hstar : ocomp laws (otensor laws (oadj laws c) (oid laws H)) (ocomp laws (oadj laws μ) η) = c) :
    oadj laws (stateOpO laws d hdd (ocomp laws Φ c)) = stateOpO laws d hdd (ocomp laws Φ c) := by
  have hB := obimod_stateOpO (laws := laws) hdd (obimod_ocomp hΦ hc)
  have hcA := obimod_chartActO (laws := laws) hdd hΦ
  have hoc : R.OBimod laws (otensor laws (oid laws [d]) c) := obimod_otensor (obimod_oid laws _) hc
  apply wordRd_injective laws (obimod_oadj laws hB) hB
  rw [wordRd_oadj laws hB, stateOpO_ocomp_eq_chartActO hdd hΦ c, wordRd_ocomp laws hoc hcA,
    wordRd_otensor_oid_left laws [d] hc]
  -- the laws of the copy in the word category
  have wE : wordRd laws c ≫ wordRd laws E = wordRd laws c := by rw [← wordRd_ocomp laws hc hEb, hcE]
  have hca := obimod_oadj laws hc
  have hγ : R.OBimod laws (ocomp laws (oadj laws μ) η) := obimod_ocomp (obimod_oadj laws hμ) hη
  have wstar : (wordRd laws η ≫ (wordDagger laws).adjoint (wordRd laws μ)) ≫
      ((wordDagger laws).adjoint (wordRd laws c) ▷ (⟨H⟩ : WordCat laws)) ≫ (λ_ (⟨H⟩ : WordCat laws)).hom =
      wordRd laws c := by
    have h := congrArg (wordRd laws) hstar
    rw [wordRd_ocomp laws hγ (obimod_otensor hca (obimod_oid laws H)), wordRd_ocomp laws hη (obimod_oadj laws hμ),
      wordRd_otensor_oid_right laws hca, wordRd_oadj laws hμ, wordRd_oadj laws hc] at h
    rw [leftUnitor_hom_word]
    erw [Category.comp_id]
    exact h
  have wcen : (ρ_ (⟨H⟩ : WordCat laws)).inv ≫ ((⟨H⟩ : WordCat laws) ◁ wordRd laws c) ≫ wordRd laws μ =
      (λ_ (⟨H⟩ : WordCat laws)).inv ≫ (wordRd laws c ▷ (⟨H⟩ : WordCat laws)) ≫ wordRd laws μ := by
    have h := congrArg (wordRd laws) hcen
    have hot : R.OBimod laws (otensor laws (oid laws H) c) := obimod_otensor (obimod_oid laws _) hc
    rw [wordRd_ocomp laws (obimod_ocast (List.append_nil H) rfl hot) hμ, wordRd_ocast_append_nil,
      wordRd_otensor_oid_left laws H hc, wordRd_copyCutO hμ hc] at h
    simp only [Category.assoc] at h
    exact h
  have rs := Structure.copairing_right_star (wordDagger laws) (wordRd laws μ) (wordRd laws η) (wordRd laws c) wcen
    wstar
  have g := Structure.stateAct_adjoint_of_star (wordDagger laws) (wordRd laws (chartActO laws d hdd Φ))
    (wordRd laws E) (wordRd laws μ) (wordRd laws η) hA (wordRd laws c) wE rs
  have hρ : (ρ_ (⟨[d]⟩ : WordCat laws)).inv = 𝟙 _ :=
    (eqToHom_word_nil_right laws [d] rfl).symm.trans (eqToHom_refl _ _)
  rw [hρ, Category.id_comp] at g
  exact g

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
