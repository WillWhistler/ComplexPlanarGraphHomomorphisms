module

public import SymPlGH.Evaluation.Symmetric.OrbitCutFermion
public import SymPlGH.Evaluation.Symmetric.FermionHalfBraiding

/-!
# A fermion of the pointed cut category with another square

See Section 17. The roster cut moved by a fermion is the label of
`b ⊗ f`, determined by the object `f` alone (`PointedLabels.labelShift_unique`). So a fermion of the pointed cut
category with its square replaced by another unitary square that contracts is again a fermion
(`CutFermion.withSquare`). A fermion half-braiding for a square makes the square contract
(`FermionBraiding.contracts`), so every unitary square with a fermion half-braiding serves
(`CutFermion.withFermionBraiding`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

universe u

section Contract

universe v₃ w₃

variable {Q₃ : Type w₃} [Category.{v₃} Q₃] [Preadditive Q₃] [Linear ℂ Q₃] [MonoidalCategory Q₃]
  [MonoidalPreadditive Q₃] [MonoidalLinear ℂ Q₃] {d₃ : MonoidalDagger Q₃}

/-- **A fermion half-braiding makes its square contract** (Lemma 17.16: `epsilon (x) I_f = I_f (x) epsilon`): the
centre condition at the fermion, with self-passage `-1` twice. -/
theorem FermionBraiding.contracts {f : Q₃} {ε : f ⊗ f ≅ 𝟙_ Q₃} (B : FermionBraiding d₃ f ε) :
    (α_ f f f).hom ≫ (f ◁ ε.hom) ≫ (ρ_ f).hom = (ε.hom ▷ f) ≫ (λ_ f).hom := by
  have h := B.centre f
  rw [B.self, ← neg_one_smul ℂ (𝟙 (f ⊗ f)), MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight] at h
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp, neg_mul, one_mul, neg_neg, one_smul,
    Iso.inv_hom_id_assoc] at h
  rw [h, Iso.hom_inv_id_assoc]

end Contract


variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] {S : CompletedOrbitSelection N Ab}

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal

local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

namespace CutFermion

variable {squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g}

/-- **The fermion with another unitary square that contracts** (Lemma 17.16): the labels moved by the fermion are
determined by the fermion alone, so the fermion moves every roster cut for the new square too. -/
def withSquare (cf : CutFermion S squares) (ε : cf.obj ⊗ cf.obj ≅ 𝟙_ (OC)) (hu : (DOC).adjoint ε.hom = ε.inv)
    (hc : (α_ cf.obj cf.obj cf.obj).hom ≫ (cf.obj ◁ ε.hom) ≫ (ρ_ cf.obj).hom = (ε.hom ▷ cf.obj) ≫ (λ_ cf.obj).hom) :
    CutFermion S squares where
  obj := cf.obj
  square := ε
  unitary := hu
  contracts := hc
  free r := by
    have e := (orbitRosterPointed S squares).labelShift_unique ((orbitRosterPointed S squares).labelShiftIso ε r)
      ((orbitRosterPointed S squares).labelShiftIso cf.square r)
    rw [e]
    exact cf.free r

/-- **The fermion with a unitary square for which it has a fermion half-braiding** (Lemma 17.16). -/
def withFermionBraiding (cf : CutFermion S squares) (ε : cf.obj ⊗ cf.obj ≅ 𝟙_ (OC))
    (hu : (DOC).adjoint ε.hom = ε.inv) (B : FermionBraiding (DOC) cf.obj ε) : CutFermion S squares :=
  cf.withSquare ε hu B.contracts

end CutFermion

end SymPlGH.Evaluation.Symmetric
