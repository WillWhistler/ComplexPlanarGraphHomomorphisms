module

public import SymPlGH.Literature.CompactOpeningCompletion
public import SymPlGH.Literature.CompactOpeningUnitSpectrumAction
public import SymPlGH.Literature.CompactOpeningOrbitMonoidalQuotient

/-!
# The selected orbit of the completed unit

The completed unit supplies its own character space and action.
The scalar ideal passes all label generators and hence all objects
with finite label resolutions. The quotient reads the original
scalar at every point of the selected orbit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory ComplexDagger WeakDual
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : ComplexDagger C} (N : CStarNorm d) [T : N.TensorContractive]

noncomputable local instance : MonoidalCategory N.Completed := N.monoidalCompleted T
local instance : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
local instance : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear

local notation "Q" => N.Completed

/-- The actual unit algebra of the completed tensor category. -/
@[instance_reducible]
def completedUnitAlgebra : CommCStarAlgebra (End (𝟙_ (Q))) :=
  N.completedEndCommCStarAlgebra (𝟙_ C) (fun f g =>
    congrArg End.asHom (unitEnd_mul_comm (End.of g) (End.of f)))

noncomputable local instance : CommCStarAlgebra (End (𝟙_ (Q))) := completedUnitAlgebra N

/-- The character space of the actual unit algebra. -/
abbrev completedUnitSpectrum := characterSpace ℂ (End (𝟙_ (Q)))

def unitIdentityChart : End (𝟙_ (Q)) ≃⋆ₐ[ℂ] End (𝟙_ (Q)) :=
  StarAlgEquiv.refl ℂ _

/-- The Gelfand chart on raw unit arrows. -/
def completedUnitSpectrumChart : (𝟙_ (Q) ⟶ 𝟙_ (Q)) ≃ₗ[ℂ] C(completedUnitSpectrum N, ℂ) :=
  unitSpectrumChart (unitIdentityChart N)

/-- The unit spectrum chart is continuous. -/
theorem continuous_completedUnitSpectrumChart : Continuous (completedUnitSpectrumChart N) := by
  let metric : PseudoMetricSpace C(completedUnitSpectrum N, ℂ) := inferInstance
  let transform : End (𝟙_ (Q)) → C(completedUnitSpectrum N, ℂ) :=
    gelfandTransform ℂ (End (𝟙_ (Q)))
  have h : Isometry (End.of : (𝟙_ (Q) ⟶ 𝟙_ (Q)) → End (𝟙_ (Q))) :=
    Isometry.of_dist_eq (fun _ _ => rfl)
  have g : @Isometry (End (𝟙_ (Q))) C(completedUnitSpectrum N, ℂ) _ metric.toPseudoEMetricSpace transform :=
    gelfandTransform_isometry (End (𝟙_ (Q)))
  exact (@Isometry.continuous _ _ _ metric.toPseudoEMetricSpace transform g).comp h.continuous

/-- The unit spectrum chart sends the identity to one. -/
theorem completedUnitSpectrumChart_id : completedUnitSpectrumChart N (𝟙 (𝟙_ (Q))) = 1 := by
  change gelfandTransform ℂ (End (𝟙_ (Q))) (1 : End (𝟙_ (Q))) = 1
  exact map_one (gelfandTransform ℂ (End (𝟙_ (Q))))

/-- The unit spectrum chart is multiplicative. -/
theorem completedUnitSpectrumChart_comp (u v : 𝟙_ (Q) ⟶ 𝟙_ (Q)) :
    completedUnitSpectrumChart N (u ≫ v) =
      completedUnitSpectrumChart N u * completedUnitSpectrumChart N v :=
  unitSpectrumChart_comp (unitIdentityChart N) u v

variable (D : MonoidalDagger N.Completed) (dagger : D.toComplexDagger = N.dagger)
variable {A : Type*} [Group A]
  (L : A → N.Completed) (inverse : ∀ a, TensorInverse (L a))
  (unitIso : L 1 ≅ 𝟙_ N.Completed) (tensorIso : ∀ a b, L a ⊗ L b ≅ L (a * b))

include dagger in
theorem completedUnit_star (z : End (𝟙_ (Q))) : (star z).asHom = D.adjoint z.asHom := by
  rw [dagger]
  rfl

include dagger in
/-- The unit spectrum chart sends adjoints to conjugates. -/
theorem completedUnitSpectrumChart_adjoint (u : 𝟙_ (Q) ⟶ 𝟙_ (Q)) :
    completedUnitSpectrumChart N (D.adjoint u) = star (completedUnitSpectrumChart N u) :=
  unitSpectrumChart_adjoint (unitIdentityChart N) D (completedUnit_star N D dagger) u

/-- The label action on the actual completed unit spectrum. -/
@[instance_reducible]
def completedUnitAction : MulAction A (completedUnitSpectrum N) :=
  unitSpectrumMulAction (unitIdentityChart N) D (completedUnit_star N D dagger) L inverse unitIso tensorIso

local notation "G" => completedUnitAction N D dagger L inverse unitIso tensorIso

/-- The selected orbit ideal as a submodule of completed unit arrows. -/
def completedOrbitIdeal (y : completedUnitSpectrum N) : Submodule ℂ (𝟙_ (Q) ⟶ 𝟙_ (Q)) :=
  letI : MulAction A (completedUnitSpectrum N) :=
    completedUnitAction N D dagger L inverse unitIso tensorIso
  orbitScalarIdeal (A := A) (completedUnitSpectrumChart N) y

variable (y : completedUnitSpectrum N)

local notation "J" => completedOrbitIdeal N D dagger L inverse unitIso tensorIso y
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel (J))

include D dagger L inverse unitIso tensorIso y in
/-- The finite-orbit relation respects composition in the completed category. -/
theorem completedOrbitCongruence : Congruence (closedOrbitRel (J)) :=
  closedOrbitRel_congruence (J) (fun f => N.continuous_precomp f) (fun g => N.continuous_postcomp g)

include D dagger L inverse unitIso tensorIso y in
/-- Each invertible label passes the selected ideal. -/
theorem completed_label_passes (a : A) : PassesUnitIdeal (J) (L a) :=
  passesUnitIdeal_of_unitSpectrumAction (unitIdentityChart N) D (completedUnit_star N D dagger)
    L inverse unitIso tensorIso y a

/-- A finite splitting of the identity of every object through the labels. -/
class HasFiniteLabelResolutions : Prop where
  resolution : ∀ W : N.Completed, ∃ (n : ℕ) (label : Fin n → A) (p : ∀ i, W ⟶ L (label i))
    (e : ∀ i, L (label i) ⟶ W), ∑ i, p i ≫ e i = 𝟙 W

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] T [Group A] in
/-- An algebraic resolution gives the same resolution in the completion. -/
theorem hasFiniteLabelResolutions_of_algebraic (label : A → C)
    (resolve : ∀ W : C, ∃ (n : ℕ) (j : Fin n → A) (p : ∀ i, W ⟶ label (j i))
      (e : ∀ i, label (j i) ⟶ W), ∑ i, p i ≫ e i = 𝟙 W) :
    HasFiniteLabelResolutions N (fun a => N.toCompleted.obj (label a)) where
  resolution W := by
    let X : C := W
    obtain ⟨n, j, p, e, total⟩ := resolve X
    refine ⟨n, j, fun i => N.toCompleted.map (p i), fun i => N.toCompleted.map (e i), ?_⟩
    change (∑ i, N.toCompleted.map (p i) ≫ N.toCompleted.map (e i)) = 𝟙 (N.toCompleted.obj X)
    calc
      _ = ∑ i, N.toCompleted.map (p i ≫ e i) :=
        Finset.sum_congr rfl (fun i _ => (N.toCompleted.map_comp (p i) (e i)).symm)
      _ = _ := by rw [← N.toCompleted.map_sum (fun i => p i ≫ e i), total, N.toCompleted.map_id]

include D dagger L inverse unitIso tensorIso y in
/-- The closed orbit relation of the completed unit is whisker stable. -/
theorem completed_orbit_whisker_stable (resolve : HasFiniteLabelResolutions N L) :
    CategoryTheory.Quotient.WhiskerStable (closedOrbitRel (J)) := by
  let := completedOrbitCongruence N D dagger L inverse unitIso tensorIso y
  refine closedOrbitWhiskerStable_of_resolutions (J)
    (fun W => N.continuous_completed_whiskerLeft W)
    (fun W => N.continuous_completed_whiskerRight W) ?_
  intro W
  obtain ⟨n, label, p, e, total⟩ := resolve.resolution W
  exact ⟨n, L ∘ label, p, e, total,
    fun i => completed_label_passes N D dagger L inverse unitIso tensorIso y (label i)⟩

include D dagger L inverse unitIso tensorIso y in
theorem completedOrbitIdeal_adjoint {z : 𝟙_ (Q) ⟶ 𝟙_ (Q)} (hz : z ∈ J) :
    D.adjoint z ∈ J := by
  let := (G)
  exact orbitScalarIdeal_adjoint D (completedUnitSpectrumChart N) y
    (unitSpectrumChart_adjoint (unitIdentityChart N) D (completedUnit_star N D dagger)) hz

include dagger in
theorem continuous_completedDagger {X Y : Q} :
    Continuous (fun f : X ⟶ Y => D.adjoint f) := by
  rw [dagger]
  exact (N.completedAdjoint (X := (show C from X)) (Y := (show C from Y))).continuous

local notation "O" => CategoryTheory.Quotient (closedOrbitRel (J))

section Tensor

variable [resolve : HasFiniteLabelResolutions N L]

local instance : Congruence (closedOrbitRel (J)) :=
  completedOrbitCongruence N D dagger L inverse unitIso tensorIso y

local instance : CategoryTheory.Quotient.WhiskerStable (closedOrbitRel (J)) :=
  completed_orbit_whisker_stable N D dagger L inverse unitIso tensorIso y resolve

/-- The tensor of the completed category passes to the selected orbit. -/
@[instance_reducible]
def completedOrbitMonoidal : MonoidalCategory (O) := closedOrbitMonoidal (J)

local instance : MonoidalCategory (O) :=
  completedOrbitMonoidal N D dagger L inverse unitIso tensorIso y

/-- The orbit quotient of the completion is monoidal preadditive. -/
theorem completed_orbit_monoidal_preadditive : MonoidalPreadditive (O) :=
  closed_orbit_monoidal_preadditive (J)

local instance : MonoidalPreadditive (O) :=
  completed_orbit_monoidal_preadditive N D dagger L inverse unitIso tensorIso y

/-- The orbit quotient of the completion is monoidal linear. -/
theorem completed_orbit_monoidal_linear : MonoidalLinear ℂ (O) :=
  closed_orbit_monoidal_linear (J)

/-- The projection is strong monoidal with the inherited comparisons. -/
@[instance_reducible]
def completedOrbitProjectionMonoidal : (q).Monoidal :=
  closedOrbitProjectionMonoidal (J)

local instance : (q).Monoidal := completedOrbitProjectionMonoidal N D dagger L inverse unitIso tensorIso y

/-- The orbit projection transports the actual right duals of its objects. -/
@[instance_reducible]
def completedOrbitRightRigid [RightRigidCategory N.Completed] : RightRigidCategory (O) where
  rightDual X :=
    { rightDual := (q).obj (X.as ᘁ)
      exact := transportedExactPairing (I := (q)) X.as (X.as ᘁ) }

/-- The orbit projection transports the actual left duals of its objects. -/
@[instance_reducible]
def completedOrbitLeftRigid [LeftRigidCategory N.Completed] : LeftRigidCategory (O) where
  leftDual X :=
    { leftDual := (q).obj (ᘁ X.as)
      exact := transportedExactPairing (I := (q)) (ᘁ X.as) X.as }

/-- The actual adjoint of the completed opening descends. -/
def completedOrbitMonoidalDagger : MonoidalDagger (O) :=
  closedOrbitMonoidalDaggerOfContinuity (J) D
    (fun hz => completedOrbitIdeal_adjoint N D dagger L inverse unitIso tensorIso y hz)
    (continuous_completedDagger N D dagger)

/-- The adjoint on the orbit quotient is induced by the adjoint of the completion. -/
@[simp]
theorem completedOrbitAdjoint_map {X Y : Q} (f : X ⟶ Y) :
    (completedOrbitMonoidalDagger N D dagger L inverse unitIso tensorIso y).adjoint ((q).map f) =
      (q).map (D.adjoint f) := rfl

end Tensor

section Read

variable [Finite A]

/-- The quotient unit is the function space on the orbit of the chosen character. -/
def completedOrbitUnitRead :
    letI := (G)
    letI := completedOrbitCongruence N D dagger L inverse unitIso tensorIso y
    ((q).obj (𝟙_ (Q)) ⟶ (q).obj (𝟙_ (Q))) ≃ₗ[ℂ] (MulAction.orbit A y → ℂ) :=
  letI := (G)
  letI : Congruence (closedOrbitRel (orbitScalarIdeal (A := A) (completedUnitSpectrumChart N) y)) :=
    completedOrbitCongruence N D dagger L inverse unitIso tensorIso y
  closedOrbitUnitRead (completedUnitSpectrumChart N) y (unitSpectrumChart_comp (unitIdentityChart N))
    (continuous_completedUnitSpectrumChart N)

/-- At every orbit point, the orbit unit readout of the image of `u` is the value of the unit
    spectrum chart of `u`. -/
theorem completedOrbitUnitRead_map (u : 𝟙_ (Q) ⟶ 𝟙_ (Q)) :
    letI := (G)
    letI := completedOrbitCongruence N D dagger L inverse unitIso tensorIso y
    ∀ x : MulAction.orbit A y,
      completedOrbitUnitRead N D dagger L inverse unitIso tensorIso y ((q).map u) x =
        completedUnitSpectrumChart N u x := by
  let := (G)
  let : Congruence (closedOrbitRel (orbitScalarIdeal (A := A) (completedUnitSpectrumChart N) y)) :=
    completedOrbitCongruence N D dagger L inverse unitIso tensorIso y
  intro x
  exact closedOrbitUnitRead_map (completedUnitSpectrumChart N) y (completedUnitSpectrumChart_comp N)
    (continuous_completedUnitSpectrumChart N) u x

/-- Completion and passage to the orbit preserve every algebraic scalar. -/
theorem completedOrbitUnitRead_scalar (z : ℂ) :
    letI := (G)
    letI := completedOrbitCongruence N D dagger L inverse unitIso tensorIso y
    ∀ x : MulAction.orbit A y,
      completedOrbitUnitRead N D dagger L inverse unitIso tensorIso y
        ((q).map (N.toCompleted.map (z • 𝟙 (𝟙_ C)))) x = z := by
  let := (G)
  let := completedOrbitCongruence N D dagger L inverse unitIso tensorIso y
  intro x
  rw [N.toCompleted.map_smul, N.toCompleted.map_id]
  let : Congruence (closedOrbitRel (orbitScalarIdeal (A := A) (completedUnitSpectrumChart N) y)) :=
    completedOrbitCongruence N D dagger L inverse unitIso tensorIso y
  exact closedOrbitUnitRead_scalar (completedUnitSpectrumChart N) y
    (unitSpectrumChart_comp (unitIdentityChart N)) (continuous_completedUnitSpectrumChart N)
    (completedUnitSpectrumChart_id N) z x

end Read

end SymPlGH.CompactOpening
