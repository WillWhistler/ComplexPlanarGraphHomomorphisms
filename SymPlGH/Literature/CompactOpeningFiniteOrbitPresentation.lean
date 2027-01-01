module

public import SymPlGH.Literature.CompactOpeningOrbitSeparation
public import SymPlGH.Literature.CompactOpeningPointedCorners
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite Hom spaces in the pointed orbit

The endomorphisms of each point cut of an invertible label are scalar.
Adjoint-square separation makes the Hom of two such cuts zero or
one-dimensional. Finite resolutions transfer the resulting
finite-dimensionality to the entire selected orbit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory ComplexDagger
open scoped Classical

section Linear

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C]
variable {W X Y Z : C}

def CompactOpeningFiniteOrbitPresentation.sandwich (p : W ⟶ X) (q : Y ⟶ Z) : (X ⟶ Y) →ₗ[ℂ] (W ⟶ Z) :=
  (Linear.leftComp ℂ Z p).comp (Linear.rightComp ℂ X q)
open CompactOpeningFiniteOrbitPresentation

private theorem sandwich_apply (p : W ⟶ X) (q : Y ⟶ Z) (f : X ⟶ Y) :
    sandwich p q f = p ≫ f ≫ q := rfl

/-- Finite split resolutions give an injective linear family of blocks. -/
theorem finiteDimensional_hom_of_resolutions {ι κ : Type*} [Fintype ι] [Fintype κ]
    {L : ι → C} {M : κ → C}
    (p : ∀ i, X ⟶ L i) (e : ∀ i, L i ⟶ X) (q : ∀ j, Y ⟶ M j) (v : ∀ j, M j ⟶ Y)
    (xTotal : ∑ i, p i ≫ e i = 𝟙 X) (yTotal : ∑ j, q j ≫ v j = 𝟙 Y)
    (finiteLabels : ∀ i j, FiniteDimensional ℂ (L i ⟶ M j)) :
    FiniteDimensional ℂ (X ⟶ Y) := by
  let (i : ι) (j : κ) := finiteLabels i j
  let packing := LinearMap.pi fun i => LinearMap.pi fun j => sandwich (e i) (q j)
  have reconstruct (f : X ⟶ Y) : ∑ i, ∑ j, p i ≫ packing f i j ≫ v j = f := by
    rw [Finset.sum_comm]
    simpa only [packing, LinearMap.pi_apply, sandwich_apply, Preadditive.comp_sum,
      Preadditive.sum_comp, Category.assoc, Category.id_comp, Category.comp_id] using
      (congrArg₂ (fun a b => a ≫ f ≫ b) xTotal yTotal)
  exact Module.Finite.of_injective packing (fun {f g} eq => by
    rw [← reconstruct f, ← reconstruct g, eq])

end Linear

namespace UnitPointChart

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {P : Type*} (chart : UnitPointChart (C := C) P) {X Y : C}

/-- The subspace of arrows supported on two point cuts. -/
def homCorner (x y : P) : Submodule ℂ (X ⟶ Y) :=
  (CompactOpeningFiniteOrbitPresentation.sandwich (chart.cut X x) (chart.cut Y y)).range

/-- A morphism lies in a hom corner exactly when the cuts fix it. -/
theorem mem_homCorner (x y : P) (f : X ⟶ Y) :
    f ∈ chart.homCorner x y ↔ chart.cut X x ≫ f ≫ chart.cut Y y = f := by
  constructor
  · rintro ⟨g, rfl⟩
    simp only [sandwich_apply]
    calc
      _ = (chart.cut X x ≫ chart.cut X x) ≫ g ≫ (chart.cut Y y ≫ chart.cut Y y) := by
        simp only [Category.assoc]
      _ = _ := by rw [chart.cut_idempotent, chart.cut_idempotent]
  · exact fun h => ⟨f, h⟩

variable (D : MonoidalDagger C)
  (starRead : ∀ f x, chart.read (D.adjoint f) x = star (chart.read f x))
  (invX : TensorInverse X) (invY : TensorInverse Y)
  (anisotropy : ∀ f : X ⟶ Y, f ≫ D.adjoint f = 0 → f = 0)

include D starRead invX invY anisotropy in
/-- Each point Hom between invertible labels is finite dimensional,
with at most one independent arrow. -/
theorem finiteDimensional_homCorner (x y : P) :
    FiniteDimensional ℂ (chart.homCorner (X := X) (Y := Y) x y) := by
  let S := chart.homCorner (X := X) (Y := Y) x y
  by_cases existsArrow : ∃ f : S, (f : X ⟶ Y) ≠ 0
  · obtain ⟨f, hf⟩ := existsArrow
    obtain ⟨_, span⟩ := chart.cut_nonzero_arrow D starRead invX invY x y f
      ((chart.mem_homCorner x y (f : X ⟶ Y)).mp f.property) hf (anisotropy f)
    apply Module.Finite.of_surjective ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight f)
    intro g
    obtain ⟨c, hc, _⟩ := span (g : X ⟶ Y) ((chart.mem_homCorner x y (g : X ⟶ Y)).mp g.property)
    exact ⟨c, Subtype.ext hc.symm⟩
  · push Not at existsArrow
    apply Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] S)
    exact fun f => ⟨0, Subtype.ext (existsArrow f).symm⟩

include D starRead invX invY anisotropy in
/-- Resumming the point cuts recovers every arrow of two labels. -/
theorem finiteDimensional_hom_of_invertible [Fintype P] :
    FiniteDimensional ℂ (X ⟶ Y) := by
  let (x y : P) : FiniteDimensional ℂ (CompactOpeningFiniteOrbitPresentation.sandwich (chart.cut X x) (chart.cut Y y)).range :=
    chart.finiteDimensional_homCorner D starRead invX invY anisotropy x y
  let packing := LinearMap.pi fun x => LinearMap.pi fun y =>
    (CompactOpeningFiniteOrbitPresentation.sandwich (chart.cut X x) (chart.cut Y y)).rangeRestrict
  have reconstruct (f : X ⟶ Y) : ∑ x : P, ∑ y : P, (packing f x y : X ⟶ Y) = f := by
    change ∑ x : P, ∑ y : P, chart.cut X x ≫ f ≫ chart.cut Y y = f
    rw [Finset.sum_comm]
    simpa only [Preadditive.comp_sum, Preadditive.sum_comp, Category.id_comp, Category.comp_id] using
      (congrArg₂ (fun a b => a ≫ f ≫ b) (chart.cut_sum X) (chart.cut_sum Y))
  exact Module.Finite.of_injective packing (fun {f g} eq => by
    rw [← reconstruct f, ← reconstruct g, eq])

end UnitPointChart

section Completed

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

noncomputable local instance : MonoidalCategory N.Completed := N.monoidalCompleted T
local instance : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
local instance : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
noncomputable local instance : CommCStarAlgebra (End (𝟙_ N.Completed)) := completedUnitAlgebra N

variable (D : MonoidalDagger N.Completed) (dagger : D.toComplexDagger = N.dagger)
  {A : Type*} [Group A] [Finite A] (L : A → N.Completed) (labelInverse : ∀ a, TensorInverse (L a))
  (unitIso : L 1 ≅ 𝟙_ N.Completed) (tensorIso : ∀ a b, L a ⊗ L b ≅ L (a * b))
  (y : completedUnitSpectrum N) [resolve : HasFiniteLabelResolutions N L]

local notation "J" => completedOrbitIdeal N D dagger L labelInverse unitIso tensorIso y
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger N D dagger L labelInverse unitIso tensorIso y

local instance : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N D dagger L labelInverse unitIso tensorIso y
local instance : CategoryTheory.Quotient.WhiskerStable (closedOrbitRel (J)) :=
  completed_orbit_whisker_stable N D dagger L labelInverse unitIso tensorIso y resolve
local instance : MonoidalCategory (O) :=
  completedOrbitMonoidal N D dagger L labelInverse unitIso tensorIso y
local instance : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N D dagger L labelInverse unitIso tensorIso y
local instance : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N D dagger L labelInverse unitIso tensorIso y

/-- The actual completed orbit has the finite point chart on its unit. -/
def completedOrbitUnitPointChart :
    letI := completedUnitAction N D dagger L labelInverse unitIso tensorIso
    UnitPointChart (C := (O)) (MulAction.orbit A y) :=
  letI := completedUnitAction N D dagger L labelInverse unitIso tensorIso
  letI : Congruence (closedOrbitRel (orbitScalarIdeal (A := A) (completedUnitSpectrumChart N) y)) :=
    completedOrbitCongruence N D dagger L labelInverse unitIso tensorIso y
  letI : CategoryTheory.Quotient.WhiskerStable
      (closedOrbitRel (orbitScalarIdeal (A := A) (completedUnitSpectrumChart N) y)) :=
    completed_orbit_whisker_stable N D dagger L labelInverse unitIso tensorIso y resolve
  closedOrbitUnitPointChart (completedUnitSpectrumChart N) y
    (completedUnitSpectrumChart_comp N) (continuous_completedUnitSpectrumChart N) (completedUnitSpectrumChart_id N)

/-- The finite point chart preserves the exact quotient dagger. -/
theorem completedOrbitUnitPointChart_star :
    letI := completedUnitAction N D dagger L labelInverse unitIso tensorIso
    ∀ f x, (completedOrbitUnitPointChart N D dagger L labelInverse unitIso tensorIso y).read ((Dq).adjoint f) x =
      star ((completedOrbitUnitPointChart N D dagger L labelInverse unitIso tensorIso y).read f x) := by
  let := completedUnitAction N D dagger L labelInverse unitIso tensorIso
  let : Congruence (closedOrbitRel (orbitScalarIdeal (A := A) (completedUnitSpectrumChart N) y)) :=
    completedOrbitCongruence N D dagger L labelInverse unitIso tensorIso y
  let : CategoryTheory.Quotient.WhiskerStable
      (closedOrbitRel (orbitScalarIdeal (A := A) (completedUnitSpectrumChart N) y)) :=
    completed_orbit_whisker_stable N D dagger L labelInverse unitIso tensorIso y resolve
  intro f x
  exact closedOrbitUnitPointChart_adjoint (completedUnitSpectrumChart N) y
    (completedUnitSpectrumChart_comp N) (continuous_completedUnitSpectrumChart N) (completedUnitSpectrumChart_id N)
    D (Dq).toComplexDagger (completedOrbitAdjoint_map N D dagger L labelInverse unitIso tensorIso y)
    (fun u z => by rw [completedUnitSpectrumChart_adjoint N D dagger]; rfl) f x

/-- All Hom spaces in a selected orbit are finite dimensional. -/
theorem completedOrbit_finiteDimensionalHom (X Y : O) : FiniteDimensional ℂ (X ⟶ Y) := by
  let := completedUnitAction N D dagger L labelInverse unitIso tensorIso
  let : Fintype (MulAction.orbit A y) :=
    (Set.finite_range (fun a : A => a • y)).fintype
  let chart := completedOrbitUnitPointChart N D dagger L labelInverse unitIso tensorIso y
  have finiteLabels (a b : A) : FiniteDimensional ℂ ((q).obj (L a) ⟶ (q).obj (L b)) :=
    chart.finiteDimensional_hom_of_invertible (Dq)
      (completedOrbitUnitPointChart_star N D dagger L labelInverse unitIso tensorIso y)
      (completedOrbitTensorInverse N D dagger L labelInverse unitIso tensorIso y (labelInverse a))
      (completedOrbitTensorInverse N D dagger L labelInverse unitIso tensorIso y (labelInverse b))
      (fun f => completedOrbit_adjointSquare_eq_zero N D dagger L labelInverse unitIso tensorIso y
        (labelInverse a) f)
  obtain ⟨n, a, px, ex, totalX⟩ := resolve.resolution X.as
  obtain ⟨m, b, py, ey, totalY⟩ := resolve.resolution Y.as
  refine finiteDimensional_hom_of_resolutions (fun i => (q).map (px i)) (fun i => (q).map (ex i))
    (fun j => (q).map (py j)) (fun j => (q).map (ey j)) ?_ ?_ (fun i j => finiteLabels (a i) (b j))
  · simp only [← Functor.map_comp]
    rw [← (q).map_sum (fun i => px i ≫ ex i), totalX]
    rfl
  · simp only [← Functor.map_comp]
    rw [← (q).map_sum (fun j => py j ≫ ey j), totalY]
    rfl

end Completed

end SymPlGH.CompactOpening
