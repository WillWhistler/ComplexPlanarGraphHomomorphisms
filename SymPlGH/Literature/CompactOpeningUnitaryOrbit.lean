module

public import SymPlGH.Literature.CompactOpeningCompletedPositive
public import SymPlGH.Literature.CompactOpeningFiniteOrbitPresentation
public import SymPlGH.Literature.CompactOpeningPointedUnitaries

/-!
# Unitary arrows on the selected orbit

The positivity theorem supplies an endomorphism square on the
source of a completed arrow. It descends to the orbit, where the
point chart reads a nonnegative scalar from that square.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory ComplexDagger

namespace UnitPointChart

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {P : Type*} (chart : UnitPointChart (C := C) P) (D : MonoidalDagger C)

/-- A supported adjoint square that has an endomorphism square root
has a nonnegative real coefficient in its source point projection. -/
theorem nonnegative_cut_square
    (starRead : ∀ u x, chart.read (D.adjoint u) x = star (chart.read u x))
    {X Y : C} (inverse : TensorInverse X) (x y : P) (f : X ⟶ Y)
    (support : chart.cut X x ≫ f ≫ chart.cut Y y = f)
    (square : ∃ g : X ⟶ X, f ≫ D.adjoint f = g ≫ D.adjoint g) :
    ∃ r : ℝ, 0 ≤ r ∧ f ≫ D.adjoint f = (r : ℂ) • chart.cut X x := by
  let p := chart.cut X x
  have pf : p ≫ f = f := by
    calc
      p ≫ f = p ≫ (p ≫ f ≫ chart.cut Y y) := congrArg (fun g => p ≫ g) support.symm
      _ = f := by rw [← Category.assoc p p, chart.cut_idempotent, support]
  have pAdjoint : D.adjoint p = p := chart.cut_adjoint D starRead X x
  have fp : D.adjoint f ≫ p = D.adjoint f := by
    simpa only [D.adjoint_comp, pAdjoint] using congrArg (fun g => D.adjoint g) pf
  obtain ⟨g, eq⟩ := square
  obtain ⟨u, rfl⟩ := (rightUnitEnd_bijective inverse).surjective g
  let t := u ≫ D.adjoint u
  let R : (𝟙_ C ⟶ 𝟙_ C) →ₗ[ℂ] (X ⟶ X) :=
    End.linearEquiv.toLinearMap.comp
      ((rightUnitEndAlgHom X).toLinearMap.comp End.linearEquiv.symm.toLinearMap)
  have comp (a b : 𝟙_ C ⟶ 𝟙_ C) : R (a ≫ b) = R a ≫ R b :=
    congrArg End.asHom ((rightUnitEndAlgHom X).map_mul (End.of b) (End.of a))
  have eqt : f ≫ D.adjoint f = R t := by
    rw [eq, rightUnitEnd_adjoint D]
    exact (comp u (D.adjoint u)).symm
  have scalar : chart.read t x = ((‖chart.read u x‖ ^ 2 : ℝ) : ℂ) := by
    change chart.read (u ≫ D.adjoint u) x = _
    rw [chart.read_comp, Pi.mul_apply, starRead, Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  refine ⟨‖chart.read u x‖ ^ 2, sq_nonneg _, ?_⟩
  calc
    f ≫ D.adjoint f = p ≫ (f ≫ D.adjoint f) ≫ p := by
      rw [Category.assoc f, ← Category.assoc p f, pf, fp]
    _ = R (chart.point x ≫ t ≫ chart.point x) := by
      rw [eqt, comp (chart.point x) (t ≫ chart.point x), comp t (chart.point x)]
      rfl
    _ = ((‖chart.read u x‖ ^ 2 : ℝ) : ℂ) • p := by
      rw [chart.point_corner, map_smul, scalar]
      rfl

end UnitPointChart

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

noncomputable local instance : MonoidalCategory N.Completed := N.monoidalCompleted T
local instance : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
local instance : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear

variable (D : MonoidalDagger N.Completed) (dagger : D.toComplexDagger = N.dagger)
  {A : Type*} [Group A] [Finite A] (L : A → N.Completed) (labelInverse : ∀ a, TensorInverse (L a))
  (unitIso : L 1 ≅ 𝟙_ N.Completed) (tensorIso : ∀ a b, L a ⊗ L b ≅ L (a * b))
  (y : completedUnitSpectrum N) [HasFiniteLabelResolutions N L]

local notation "J" => completedOrbitIdeal N D dagger L labelInverse unitIso tensorIso y
local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))
local notation "Dq" => completedOrbitMonoidalDagger N D dagger L labelInverse unitIso tensorIso y
local notation "action" => completedUnitAction N D dagger L labelInverse unitIso tensorIso
local notation "chart" => completedOrbitUnitPointChart N D dagger L labelInverse unitIso tensorIso y

local instance : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N D dagger L labelInverse unitIso tensorIso y
local instance : MonoidalCategory (O) :=
  completedOrbitMonoidal N D dagger L labelInverse unitIso tensorIso y
local instance : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N D dagger L labelInverse unitIso tensorIso y
local instance : MonoidalLinear ℂ (O) :=
  completed_orbit_monoidal_linear N D dagger L labelInverse unitIso tensorIso y

omit [Finite A] in
/-- Endomorphism square roots of completed arrows descend through
the quotient dagger. The maximal norm supplies these roots. -/
theorem completedOrbit_adjointSquare_of_endomorphismSquare {W X : N.Completed}
    (squares : ∀ f : W ⟶ X, ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g)
    (f : (q).obj W ⟶ (q).obj X) :
    ∃ g : (q).obj W ⟶ (q).obj W, f ≫ (Dq).adjoint f = g ≫ (Dq).adjoint g := by
  obtain ⟨f, rfl⟩ := (q).map_surjective f
  obtain ⟨g, hg⟩ := squares f
  refine ⟨(q).map g, ?_⟩
  rw [completedOrbitAdjoint_map, completedOrbitAdjoint_map, ← (q).map_comp, ← (q).map_comp]
  change (q).map (f ≫ D.toComplexDagger.adjoint f) = (q).map (g ≫ D.toComplexDagger.adjoint g)
  rw [dagger, hg]

/-- A nonzero arrow between two invertible label cuts gives a unitary
corner isomorphism by the positive square normalization. -/
theorem completedOrbit_cut_unitary {W X : N.Completed} (invW : TensorInverse W) (invX : TensorInverse X)
    (squares : ∀ f : W ⟶ X, ∃ g : W ⟶ W, f ≫ N.dagger.adjoint f = g ≫ N.dagger.adjoint g) :
    letI := (action)
    ∀ (x z : MulAction.orbit A y) (f : (q).obj W ⟶ (q).obj X),
      (chart).cut ((q).obj W) x ≫ f ≫ (chart).cut ((q).obj X) z = f → f ≠ 0 →
      ∃ i : IdempotentCornerIso ((chart).cut ((q).obj W) x) ((chart).cut ((q).obj X) z),
        i.IsUnitary (Dq).toComplexDagger := by
  let := (action)
  intro x z f support nonzero
  let invW' := completedOrbitTensorInverse N D dagger L labelInverse unitIso tensorIso y invW
  let invX' := completedOrbitTensorInverse N D dagger L labelInverse unitIso tensorIso y invX
  have starRead := completedOrbitUnitPointChart_star N D dagger L labelInverse unitIso tensorIso y
  obtain ⟨_, _, _, i, hi, _⟩ := (chart).cut_nonzero_arrow_unitary (Dq) starRead invW' invX' x z f support nonzero
    (completedOrbit_adjointSquare_eq_zero N D dagger L labelInverse unitIso tensorIso y invW f)
    ((chart).nonnegative_cut_square (Dq) starRead invW' x z f support
      (completedOrbit_adjointSquare_of_endomorphismSquare N D dagger L labelInverse unitIso tensorIso y squares f))
  exact ⟨i, hi⟩

end SymPlGH.CompactOpening
