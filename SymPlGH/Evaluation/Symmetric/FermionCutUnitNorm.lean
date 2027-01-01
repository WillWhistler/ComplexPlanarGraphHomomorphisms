module

public import SymPlGH.Evaluation.Symmetric.OrbitCutSuperCoords
public import SymPlGH.Evaluation.Symmetric.FermionSuperCentre

/-!
# The unit of the super coordinates at a fermion of the pointed cut category has its standard norm

See Lemmas 17.16 and 17.19 and Section 17: the counit is a trace by the unitarity of the coordinates of the cup and
the standardness of the cup at the cut.

When the unit is a combination of the even points only, the cup coordinates `Σ_i e_i M̄(a, b, i)` over all points
are the sums over the even points (`cupCoeff_of_even_unit`). So the unitary cup coordinates on the even and on the
odd points at a fermion of the pointed cut category (`fermionCut_cupCoord_unitary`) give, with the special law of the
rescaled coordinates and the parity of the products, the unit its standard norm `|s⁻¹ e|² = n`
(`fermionCut_unitNorm`, from `unitNorm_of_cupCoeff`), in particular for super points
(`fermionCut_unitNorm_of_superPoints`).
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

/-- **The cup coordinates of a unit on the even points** are the sums over the even points. -/
theorem cupCoeff_of_even_unit {m m' : ℕ} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ}
    {e : Fin m ⊕ Fin m' → ℂ} (hE : e = Sum.elim (fun i => e (.inl i)) 0) (a b : Fin m ⊕ Fin m') :
    cupCoeff M e a b = ∑ i, e (.inl i) * star (M a b (.inl i)) := by
  have h0 : ∀ j : Fin m', e (.inr j) = 0 := fun j => by rw [hE]; rfl
  rw [cupCoeff, Fintype.sum_sum_type]
  simp only [h0, zero_mul, Finset.sum_const_zero, add_zero]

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

/-- **The unit of the super coordinates at a fermion of the pointed cut category has its standard
norm** (Lemmas 15.17 and 17.19): if the read cup `η μ^*` of a word is standard in the regular fibre
over the roster and graded by a
projection `Π` resolved by orthonormal even points `U` and odd points `V` on the fermion, whose products have the
coefficients `M` of a frame and whose unit is the combination of the even points with the coefficients `e`, and the
coordinates `s M` rescaled are special, then `|s⁻¹ e|² = n`. -/
theorem fermionCut_unitNorm (cf : CutFermion S squares) (Lf : LeftFermion cf.move)
    (R : GeneratedReading (DOC) A) {X : Word L} (ω : A.homSpan .empty (.tensor X X))
    (hstd : Ordinary.CupStandard (orbitCutRegularFibre S squares R) ω)
    {m m' : ℕ} {Pr : R.w X ⟶ R.w X} {U : Fin m → (𝟙_ (OC) ⟶ R.w X)} {V : Fin m' → (cf.obj ⟶ R.w X)}
    {μ : R.w X ⊗ R.w X ⟶ R.w X} {η : 𝟙_ (OC) ⟶ R.w X}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
    (orthU : ∀ i i', U i' ≫ (DOC).adjoint (U i) = (if i = i' then (1 : ℂ) else 0) • 𝟙 _)
    (orthV : ∀ j j', V j' ≫ (DOC).adjoint (V j) = (if j = j' then (1 : ℂ) else 0) • 𝟙 _)
    (total : Pr = ∑ i, (DOC).adjoint (U i) ≫ U i + ∑ j, (DOC).adjoint (V j) ≫ V j)
    (ee : ∀ i j, (λ_ (𝟙_ (OC))).inv ≫ (U i ⊗ₘ U j) ≫ μ = ∑ k, M (.inl i) (.inl j) (.inl k) • U k)
    (oo : ∀ i j, cf.square.inv ≫ (V i ⊗ₘ V j) ≫ μ = ∑ k, M (.inr i) (.inr j) (.inl k) • U k)
    (unit : η = ∑ k, e (.inl k) • U k)
    (hread : Ordinary.Palette.readCup R ω = η ≫ (DOC).adjoint μ)
    (hgr : Ordinary.Palette.readCup R ω ≫ (Pr ▷ R.w X) = Ordinary.Palette.readCup R ω ≫ (R.w X ◁ Pr))
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix
      (Matrix.of fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k))
      (colOf fun k => s⁻¹ * e (eqv.symm k)) 1)
    (hM : M = GeneratedReading.frameM (fun i j k => M (.inl i) (.inl j) (.inl k))
      (fun i j k => M (.inl i) (.inr j) (.inr k)) (fun i j k => M (.inr i) (.inl j) (.inr k))
      (fun i j k => M (.inr i) (.inr j) (.inl k)))
    (hE : e = Sum.elim (fun i => e (.inl i)) 0) :
    star (fun k => s⁻¹ * e (eqv.symm k)) ⬝ᵥ (fun k => s⁻¹ * e (eqv.symm k)) = n := by
  obtain ⟨hCe, hCo⟩ := fermionCut_cupCoord_unitary S cf Lf R ω hstd orthU orthV total ee oo unit hread hgr
  refine unitNorm_of_cupCoeff eqv hs laws.special hM hE (fun n' b => ?_) (fun n' b => ?_)
  · simp only [cupCoeff_of_even_unit hE]
    exact hCe n' b
  · simp only [cupCoeff_of_even_unit hE]
    exact hCo n' b

/-- **The unit of super points at a fermion of the pointed cut category has its standard norm**
(Lemmas 15.17 and 17.19):
for super points `U`, `V` on the fermion resolving `Π` with the coefficients `M`, `e`, if the read cup `η μ^*` is
standard in the regular fibre over the roster and graded by `Π` and the coordinates `s M` rescaled are special, then
`|s⁻¹ e|² = n`. -/
theorem fermionCut_unitNorm_of_superPoints (cf : CutFermion S squares) (Lf : LeftFermion cf.move)
    (R : GeneratedReading (DOC) A) {X : Word L} (ω : A.homSpan .empty (.tensor X X))
    (hstd : Ordinary.CupStandard (orbitCutRegularFibre S squares R) ω)
    {m m' : ℕ} {Pr : R.w X ⟶ R.w X} {U : Fin m → (𝟙_ (OC) ⟶ R.w X)} {V : Fin m' → (cf.obj ⟶ R.w X)}
    {μ : R.w X ⊗ R.w X ⟶ R.w X} {η : 𝟙_ (OC) ⟶ R.w X}
    {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints (DOC) cf.square Pr U V μ η M e)
    (hread : Ordinary.Palette.readCup R ω = η ≫ (DOC).adjoint μ)
    (hgr : Ordinary.Palette.readCup R ω ≫ (Pr ▷ R.w X) = Ordinary.Palette.readCup R ω ≫ (R.w X ◁ Pr))
    {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix
      (Matrix.of fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k))
      (colOf fun k => s⁻¹ * e (eqv.symm k)) 1) :
    star (fun k => s⁻¹ * e (eqv.symm k)) ⬝ᵥ (fun k => s⁻¹ * e (eqv.symm k)) = n :=
  fermionCut_unitNorm S cf Lf R ω hstd hP.orthU hP.orthV hP.total hP.ee hP.oo hP.unit hread hgr eqv hs laws
    hP.shapeM hP.shapeE

end SymPlGH.Evaluation.Symmetric
