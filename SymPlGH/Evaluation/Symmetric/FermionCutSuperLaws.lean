module

public import SymPlGH.Evaluation.Symmetric.FermionCutUnitNorm
public import SymPlGH.Evaluation.Symmetric.FermionMovePointFree
public import SymPlGH.Algebra.SuperStar.FrobeniusCoords

/-!
# The laws and the unit norm of super points at a fermion of the pointed cut category

See Lemmas 17.16 and 17.19 (`ε ⊗ I_f = I_f ⊗ ε`). A fermion of the pointed cut category has no points and no copoints
(`FermionMove.point_eq_zero`, `FermionMove.copoint_eq_zero`), is nonzero (`cutFermion_id_ne_zero`), and its two
contractions through the square agree in inverse form (`cutFermion_square_coherent`, from `CutFermion.contracts`).
So super points on it whose product is associative, unital, Frobenius, graded by the projection they resolve and
special with the scale `s` have rescaled coordinates forming a special dagger Frobenius matrix algebra, whose unit has
its standard norm when the read cup is standard and graded (`cutFermion_laws_norm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.CopyPartition SymPlGH.Algebra.SuperStar

universe u

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : ComplexDagger C} {N : CStarNorm d} [T : N.TensorContractive]
  {Ab : Type} [Group Ab] (S : CompletedOrbitSelection N Ab)

attribute [local instance] orbitFibreCompletedMonoidal orbitFibreCompletedPreadditive orbitFibreCompletedLinear
  orbitFibreResolves orbitFibreCongruence orbitFibreMonoidal orbitFibrePreadditive orbitFibreLinear
  orbitFibreKaroubiMonoidal' orbitFibreKaroubiLinear orbitFibreKaroubiPreadditive orbitFibreKaroubiMonoidalLinear
  orbitFibreProjectionMonoidal

local notation "OC" => OrbitCut N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point
local notation "DOC" => orbitCutDagger N S.dagger S.dagger_eq S.labels.obj S.labels.inverse S.labels.unitIso
  S.labels.tensorIso S.point

variable {L : Type} {A : Alphabet L}
  {squares : ∀ {W X : N.Completed} (f : W ⟶ X), ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g}

/-- The square of a cut fermion satisfies the coherence of a unitary square with the unitors. -/
theorem cutFermion_square_coherent (cf : CutFermion S squares) :
    (λ_ cf.obj).inv ≫ (cf.square.inv ▷ cf.obj) ≫ (α_ cf.obj cf.obj cf.obj).hom =
      (ρ_ cf.obj).inv ≫ (cf.obj ◁ cf.square.inv) := by
  have h : (cf.obj ◁ cf.square.hom) ≫ (ρ_ cf.obj).hom =
      (α_ cf.obj cf.obj cf.obj).inv ≫ (cf.square.hom ▷ cf.obj) ≫ (λ_ cf.obj).hom := by
    rw [← cf.contracts, Iso.inv_hom_id_assoc]
  have e : whiskerLeftIso cf.obj cf.square ≪≫ ρ_ cf.obj =
      (α_ cf.obj cf.obj cf.obj).symm ≪≫ whiskerRightIso cf.square cf.obj ≪≫ λ_ cf.obj :=
    Iso.ext (by simpa using h)
  have h' := congrArg Iso.inv e
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc] at h'
  exact h'.symm

/-- The identity of a cut fermion is nonzero. -/
theorem cutFermion_id_ne_zero (cf : CutFermion S squares) : 𝟙 cf.obj ≠ 0 := by
  intro h
  apply orbitCut_unit_ne_zero S
  have h2 : 𝟙 (cf.obj ⊗ cf.obj) = 0 := by
    rw [← id_tensorHom_id, h, MonoidalPreadditive.zero_tensor]
  calc 𝟙 (𝟙_ (OC)) = cf.square.inv ≫ 𝟙 (cf.obj ⊗ cf.obj) ≫ cf.square.hom := by
        rw [Category.id_comp, Iso.inv_hom_id]
    _ = 0 := by rw [h2, Limits.zero_comp, Limits.comp_zero]

/-- **The laws and the unit norm of super points at a fermion of the pointed cut category** (Lemma 17.16): for super
points on the fermion resolving `Pr`, with an associative, unital and Frobenius product graded by `Pr` and special
with the scale `s`, and a read cup standard in the regular fibre and graded by `Pr`, the rescaled coordinates form a
special dagger Frobenius matrix algebra whose unit has squared norm `n`. -/
theorem cutFermion_laws_norm (cf : CutFermion S squares) (Lf : LeftFermion cf.move)
    (R : GeneratedReading (DOC) A) {X : Word L} (ω : A.homSpan .empty (.tensor X X))
    (hstd : Ordinary.CupStandard (orbitCutRegularFibre S squares R) ω)
    {m m' : ℕ} {Pr : R.w X ⟶ R.w X} {U : Fin m → (𝟙_ (OC) ⟶ R.w X)} {V : Fin m' → (cf.obj ⟶ R.w X)}
    {μ : R.w X ⊗ R.w X ⟶ R.w X} {η : 𝟙_ (OC) ⟶ R.w X}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DOC) cf.square Pr U V μ η M e)
    (hassoc : (μ ▷ R.w X) ≫ μ = (α_ _ _ _).hom ≫ (R.w X ◁ μ) ≫ μ)
    (hunitL : (η ▷ R.w X) ≫ μ = (λ_ _).hom) (hunitR : (R.w X ◁ η) ≫ μ = (ρ_ _).hom)
    (hfrob : (R.w X ◁ (DOC).adjoint μ) ≫ (α_ _ _ _).inv ≫ (μ ▷ R.w X) = μ ≫ (DOC).adjoint μ)
    (hgr : (Pr ▷ R.w X) ≫ μ ≫ Pr = (Pr ⊗ₘ Pr) ≫ μ)
    (hread : Ordinary.Palette.readCup R ω = η ≫ (DOC).adjoint μ)
    (hgrc : Ordinary.Palette.readCup R ω ≫ (Pr ▷ R.w X) = Ordinary.Palette.readCup R ω ≫ (R.w X ◁ Pr))
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (hco : (s * star s) • ((DOC).adjoint ((Pr ⊗ₘ Pr) ≫ μ) ≫ ((Pr ⊗ₘ Pr) ≫ μ)) = Pr) :
    SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1 ∧
      star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n :=
  have laws := hP.specialDaggerFrobeniusMatrix (orbitCut_unit_ne_zero S) (cutFermion_id_ne_zero S cf)
    (fun g => cf.move.point_eq_zero g) (fun g => cf.move.copoint_eq_zero g) cf.unitary
    (cutFermion_square_coherent S cf) hassoc hunitL hunitR hfrob hgr eqv hs hco
  ⟨laws, fermionCut_unitNorm_of_superPoints S cf Lf R ω hstd hP hread hgrc eqv hs laws⟩

end SymPlGH.Evaluation.Symmetric
