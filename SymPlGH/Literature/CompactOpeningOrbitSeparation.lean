module

public import SymPlGH.Literature.CompactOpeningCompletedOrbit
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Algebra.Algebra.Spectrum.Pi
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Adjoint squares on the finite orbit

For an invertible source object, the endomorphism algebra is a copy
of the unit algebra. Cutoffs on the unit spectrum approximate an
arrow by elements of the orbit ideal if its adjoint square vanishes
on the orbit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory ComplexDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

noncomputable local instance : MonoidalCategory N.Completed := N.monoidalCompleted T
local instance : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
local instance : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear

noncomputable local instance (X : N.Completed) : CStarAlgebra (End X) :=
  N.completedEndCStarAlgebra (show C from X)

noncomputable local instance : CommCStarAlgebra (End (𝟙_ N.Completed)) := completedUnitAlgebra N

variable (D : MonoidalDagger N.Completed) (dagger : D.toComplexDagger = N.dagger)

include dagger in
theorem completedEnd_star (X : N.Completed) (z : End X) : (star z).asHom = D.adjoint z.asHom := by
  rw [dagger]
  rfl

def rightUnitStarEquiv {W : N.Completed} (inverse : TensorInverse W) :
    End (𝟙_ N.Completed) ≃⋆ₐ[ℂ] End W :=
  StarAlgEquiv.ofAlgEquiv (rightUnitEndAlgEquiv inverse) (fun u => by
    apply End.ext
    change rightUnitEnd W (star u).asHom = (star (rightUnitEndAlgEquiv inverse u)).asHom
    rw [completedEnd_star N D dagger, completedEnd_star N D dagger]
    exact (rightUnitEnd_adjoint D u.asHom).symm)

/-- The spectrum chart on the endomorphisms of a tensor-invertible object. -/
def invertibleEndSpectrumChart {W : N.Completed} (inverse : TensorInverse W) :
    End W ≃⋆ₐ[ℂ] C(completedUnitSpectrum N, ℂ) :=
  (rightUnitStarEquiv N D dagger inverse).symm.trans (gelfandStarTransform (End (𝟙_ N.Completed)))

/-- The spectrum chart of the right unit endomorphism of `u` at an invertible `W` equals the
    completed unit spectrum chart of `u`. -/
@[simp]
theorem invertibleEndSpectrumChart_rightUnit {W : N.Completed} (inverse : TensorInverse W)
    (u : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) :
    invertibleEndSpectrumChart N D dagger inverse (End.of (rightUnitEnd W u)) =
      completedUnitSpectrumChart N u := by
  change (gelfandStarTransform (End (𝟙_ N.Completed)))
    ((rightUnitStarEquiv N D dagger inverse).symm (rightUnitStarEquiv N D dagger inverse (End.of u))) = _
  rw [StarAlgEquiv.symm_apply_apply]
  rfl

private theorem norm_invertibleEndSpectrumChart {W : N.Completed} (inverse : TensorInverse W) (z : End W) :
    ‖invertibleEndSpectrumChart N D dagger inverse z‖ = ‖z‖ := by
  let E := invertibleEndSpectrumChart N D dagger inverse
  exact NonUnitalStarAlgHom.norm_map E.toStarAlgHom.toNonUnitalStarAlgHom E.injective z

include dagger in
private theorem norm_completedSquare {W X : N.Completed} (f : W ⟶ X) :
    ‖End.of (f ≫ D.adjoint f)‖ = ‖f‖ ^ 2 := by
  change ‖f ≫ D.toComplexDagger.adjoint f‖ = ‖f‖ ^ 2
  rw [dagger]
  exact N.completed_cstar f

section Cutoff

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The cutoff at modulus `r`, with value one at larger moduli. -/
private def orbitCutoff (k : C(K, ℂ)) (r : ℝ) : C(K, ℂ) :=
  ⟨fun t => (min (‖k t‖ / r) 1 : ℝ), Complex.continuous_ofReal.comp
    ((k.continuous.norm.div_const r).min continuous_const)⟩

omit [CompactSpace K] in
private theorem orbitCutoff_zero (k : C(K, ℂ)) (r : ℝ) {x : K} (hx : k x = 0) :
    orbitCutoff k r x = 0 := by
  change (↑(min (‖k x‖ / r) 1) : ℂ) = 0
  simp [hx]

private theorem cutoff_square_bound (k : C(K, ℂ)) {r : ℝ} (hr : 0 < r) :
    ‖star (1 - orbitCutoff k r) * k * (1 - orbitCutoff k r)‖ ≤ r := by
  apply (ContinuousMap.norm_le _ hr.le).2
  intro x
  simp only [_root_.mul_apply, ContinuousMap.star_apply, _root_.sub_apply,
    _root_.one_apply, norm_mul, norm_star]
  by_cases hx : r ≤ ‖k x‖
  · have h : orbitCutoff k r x = 1 := by
      change (↑(min (‖k x‖ / r) 1) : ℂ) = 1
      rw [min_eq_right ((one_le_div hr).2 hx), Complex.ofReal_one]
    simp [h, hr.le]
  · have hn : ‖(1 : ℂ) - orbitCutoff k r x‖ ≤ 1 := by
      change ‖1 - (↑(min (‖k x‖ / r) 1) : ℂ)‖ ≤ 1
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
      exact sub_le_self _ (le_min (div_nonneg (norm_nonneg _) hr.le) zero_le_one)
    simpa only [one_mul, mul_one] using
      mul_le_mul (mul_le_mul hn (le_of_not_ge hx) (norm_nonneg _) zero_le_one)
        hn (norm_nonneg _) (by simpa only [one_mul] using hr.le)

end Cutoff

variable {W X : N.Completed} (inverse : TensorInverse W)
  (J : Submodule ℂ (𝟙_ N.Completed ⟶ 𝟙_ N.Completed))
  (P : Set (completedUnitSpectrum N))

/-- A vanishing square at every selected point puts the arrow in
the closed ideal for a tensor-invertible source. -/
theorem mem_closedUnitIdealHom_of_square_vanishes
    (vanishes : ∀ u : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed,
      (∀ x ∈ P, completedUnitSpectrumChart N u x = 0) → u ∈ J)
    (f : W ⟶ X)
    (atPoints : ∀ x ∈ P,
      invertibleEndSpectrumChart N D dagger inverse (End.of (f ≫ D.adjoint f)) x = 0) :
    f ∈ closedUnitIdealHom J W X := by
  let E := invertibleEndSpectrumChart N D dagger inverse
  let k := E (End.of (f ≫ D.adjoint f))
  change f ∈ closure (unitIdealHom J W X : Set (W ⟶ X))
  rw [Metric.mem_closure_iff]
  intro ε hε
  let r := (ε / 2) ^ 2
  have hr : 0 < r := sq_pos_of_pos (by positivity : 0 < ε / 2)
  let v := (completedUnitSpectrumChart N).symm (orbitCutoff k r)
  have hv : completedUnitSpectrumChart N v = orbitCutoff k r := LinearEquiv.apply_symm_apply _ _
  have hvJ : v ∈ J := vanishes v (fun x hx => by rw [hv]; exact orbitCutoff_zero k r (atPoints x hx))
  let u : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed := 𝟙 _ - v
  let p := rightUnitEnd W u
  have hu : E (End.of p) = 1 - orbitCutoff k r := by
    change E (End.of (rightUnitEnd W (𝟙 _ - v))) = _
    rw [invertibleEndSpectrumChart_rightUnit, map_sub, completedUnitSpectrumChart_id, hv]
  have sub : f - rightUnitEnd W v ≫ f = p ≫ f := by
    change f - (rightUnitEndAlgHom W (End.of v)).asHom ≫ f =
      (rightUnitEndAlgHom W (1 - End.of v)).asHom ≫ f
    rw [map_sub, map_one]
    change f - rightUnitEnd W v ≫ f = (𝟙 W - rightUnitEnd W v) ≫ f
    rw [Preadditive.sub_comp, Category.id_comp]
  refine ⟨rightUnitEnd W v ≫ f, ?_, ?_⟩
  · rw [rightUnitEnd_natural]
    exact comp_rightUnitEnd_mem J f hvJ
  · have eq : End.of ((p ≫ f) ≫ D.adjoint (p ≫ f)) =
        star (End.of p) * End.of (f ≫ D.adjoint f) * End.of p := by
      apply End.ext
      simp only [End.mul_asHom, completedEnd_star N D dagger, D.adjoint_comp, Category.assoc]
    have ht : ‖p ≫ f‖ ^ 2 ≤ r := by
      rw [← norm_completedSquare N D dagger, ← norm_invertibleEndSpectrumChart N D dagger inverse,
        eq, map_mul, map_mul, map_star]
      change ‖star (E (End.of p)) * k * E (End.of p)‖ ≤ r
      rw [hu]
      exact cutoff_square_bound k hr
    rw [dist_eq_norm, sub]
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ε / 2)).mp ht).trans_lt (by linarith)

section Quotient

variable {A : Type*} [Group A] (L : A → N.Completed) (labelInverse : ∀ a, TensorInverse (L a))
  (unitIso : L 1 ≅ 𝟙_ N.Completed) (tensorIso : ∀ a b, L a ⊗ L b ≅ L (a * b))
  (y : completedUnitSpectrum N) [HasFiniteLabelResolutions N L]

local notation "I" => completedOrbitIdeal N D dagger L labelInverse unitIso tensorIso y
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (I))
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (I))
local notation "Dq" => completedOrbitMonoidalDagger N D dagger L labelInverse unitIso tensorIso y

local instance : Congruence (closedOrbitRel (I)) :=
  completedOrbitCongruence N D dagger L labelInverse unitIso tensorIso y
local instance : MonoidalCategory (O) :=
  completedOrbitMonoidal N D dagger L labelInverse unitIso tensorIso y
local instance : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N D dagger L labelInverse unitIso tensorIso y
local instance : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N D dagger L labelInverse unitIso tensorIso y
local instance : (q).Monoidal :=
  completedOrbitProjectionMonoidal N D dagger L labelInverse unitIso tensorIso y

/-- An invertible label remains invertible in the actual orbit quotient. -/
def completedOrbitTensorInverse {W : N.Completed} (inverse : TensorInverse W) : TensorInverse ((q).obj W) where
  inverse := (q).obj inverse.inverse
  tensorInverseIso := Functor.Monoidal.μIso (q) _ _ ≪≫ (q).mapIso inverse.tensorInverseIso ≪≫
    (Functor.Monoidal.εIso (q)).symm
  inverseTensorIso := Functor.Monoidal.μIso (q) _ _ ≪≫ (q).mapIso inverse.inverseTensorIso ≪≫
    (Functor.Monoidal.εIso (q)).symm

private theorem completedOrbit_rightUnit_map {W : N.Completed} (u : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed) :
    (q).map (rightUnitEnd W u) = rightUnitEnd ((q).obj W) ((q).map u) :=
  rfl

variable [Finite A]

/-- The quotient has no nonzero arrow with zero adjoint square when
its source is a projected tensor-invertible object. -/
theorem completedOrbit_adjointSquare_eq_zero {W X : N.Completed} (inverse : TensorInverse W)
    (f : (q).obj W ⟶ (q).obj X) (zero : f ≫ (Dq).adjoint f = 0) :
    f = 0 := by
  obtain ⟨f, rfl⟩ := (q).map_surjective f
  rw [completedOrbitAdjoint_map, ← Functor.map_comp] at zero
  let u := ((rightUnitStarEquiv N D dagger inverse).symm (End.of (f ≫ D.adjoint f))).asHom
  have hu : rightUnitEnd W u = f ≫ D.adjoint f :=
    congrArg End.asHom (StarAlgEquiv.apply_symm_apply (rightUnitStarEquiv N D dagger inverse) _)
  have hq : (q).map u = 0 := by
    apply (rightUnitEnd_bijective
      (completedOrbitTensorInverse N D dagger L labelInverse unitIso tensorIso y inverse)).injective
    rw [← completedOrbit_rightUnit_map, hu, zero]
    symm
    change (rightUnitEndAlgHom ((q).obj W) 0).asHom = 0
    rw [map_zero]
    rfl
  let := completedUnitAction N D dagger L labelInverse unitIso tensorIso
  let Orbit := MulAction.orbit A y
  have atPoint (x : Orbit) : completedUnitSpectrumChart N u x = 0 := by
    rw [← completedOrbitUnitRead_map N D dagger L labelInverse unitIso tensorIso y u x, hq, map_zero]
    rfl
  have vanishes (v : 𝟙_ N.Completed ⟶ 𝟙_ N.Completed)
      (hv : ∀ x ∈ Orbit, completedUnitSpectrumChart N v x = 0) : v ∈ I :=
    (mem_orbitScalarIdeal (A := A) (completedUnitSpectrumChart N) y v).mpr
      ((mem_orbitIdeal_iff (A := A) (y := y)).mpr (fun x => hv x x.property))
  have ideal : f ∈ closedUnitIdealHom (I) W X :=
    mem_closedUnitIdealHom_of_square_vanishes N D dagger inverse (I) Orbit vanishes f
      (fun x hx => by rw [← hu, invertibleEndSpectrumChart_rightUnit]; exact atPoint ⟨x, hx⟩)
  rw [← (q).map_zero W X, CategoryTheory.Quotient.functor_map_eq_iff]
  change f - 0 ∈ closedUnitIdealHom (I) W X
  rwa [sub_zero]

end Quotient

end SymPlGH.CompactOpening
