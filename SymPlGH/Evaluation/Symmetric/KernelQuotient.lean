module

public import SymPlGH.Core.MonoidalCategoryQuotient
public import SymPlGH.Core.BraidedCategoryQuotient
public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# The quotient by the kernel of a monoidal dagger functor

Section 17: the first opening restricted
to the words of `F₁` inside the opening with the extras is the quotient of the first opening by the
arrows that vanish in the component with the extras. In general, for a monoidal, additive,
`ℂ`-linear functor `L` that preserves the daggers, the arrows identified by `L` form a congruence
stable under whiskering; the quotient is a monoidal dagger category (braided if the source is), the
projection is monoidal, and the induced functor to the target is faithful.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.ComplexDagger

open CategoryTheory MonoidalCategory

universe u v u' v'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D]
variable (L : C ⥤ D) [L.Monoidal] [L.Additive] [L.Linear ℂ]

local notation "Q" => CategoryTheory.Quotient L.homRel
local notation "q" => CategoryTheory.Quotient.functor L.homRel

/-- The kernel relation of a monoidal functor is compatible with addition. -/
theorem kernel_add {X Y : C} (f f' g g' : X ⟶ Y) (hf : L.homRel f f') (hg : L.homRel g g') :
    L.homRel (f + g) (f' + g') := by
  change L.map (f + g) = L.map (f' + g')
  rw [L.map_add, L.map_add, hf, hg]

/-- The kernel relation of a monoidal functor is compatible with scalar multiplication. -/
theorem kernel_smul (z : ℂ) {X Y : C} (f g : X ⟶ Y) (hf : L.homRel f g) :
    L.homRel (z • f) (z • g) := by
  change L.map (z • f) = L.map (z • g)
  rw [L.map_smul, L.map_smul, hf]

/-- The kernel of a monoidal functor is stable under whiskering. -/
theorem kernel_whiskerStable : CategoryTheory.Quotient.WhiskerStable L.homRel where
  left W X Y f g h := by
    change L.map (W ◁ f) = L.map (W ◁ g)
    rw [Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft]
    rw [show L.map f = L.map g from h]
  right W X Y f g h := by
    change L.map (f ▷ W) = L.map (g ▷ W)
    rw [Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight]
    rw [show L.map f = L.map g from h]

/-- `Q` is a preadditive category. -/
instance kernelPreadditive : Preadditive Q :=
  CategoryTheory.Quotient.preadditive L.homRel (fun _ _ f f' g g' hf hg => kernel_add L f f' g g' hf hg)

/-- `q` is an additive functor. -/
instance kernelFunctorAdditive : (q).Additive :=
  CategoryTheory.Quotient.functor_additive L.homRel
    (fun _ _ f f' g g' hf hg => kernel_add L f f' g g' hf hg)

/-- `Q` is a `ℂ`-linear category. -/
instance kernelLinear : Linear ℂ Q :=
  CategoryTheory.Quotient.linear ℂ _ (kernel_smul L)

/-- `q` is a `ℂ`-linear functor. -/
instance kernelFunctorLinear : (q).Linear ℂ :=
  CategoryTheory.Quotient.linear_functor ℂ _ (kernel_smul L)

/-- The monoidal structure of the kernel quotient. -/
@[instance_reducible]
def kernelMonoidal : MonoidalCategory Q :=
  CategoryTheory.Quotient.monoidalOfWhiskerStable L.homRel (kernel_whiskerStable L)

attribute [local instance] kernelMonoidal

/-- The quotient by the kernel is monoidal preadditive. -/
theorem kernel_monoidal_preadditive : MonoidalPreadditive Q :=
  CategoryTheory.Quotient.monoidal_preadditive_of_whisker_stable (stable := kernel_whiskerStable L) L.homRel

attribute [local instance] kernel_monoidal_preadditive

/-- The quotient by the kernel is monoidal linear. -/
theorem kernel_monoidal_linear : MonoidalLinear ℂ Q :=
  CategoryTheory.Quotient.monoidal_linear_of_whisker_stable (stable := kernel_whiskerStable L) L.homRel ℂ

/-- The projection onto the kernel quotient is monoidal. -/
@[instance_reducible]
def kernelProjectionMonoidal : (q).Monoidal :=
  CategoryTheory.Quotient.functorMonoidalOfWhiskerStable (stable := kernel_whiskerStable L) L.homRel

/-- The braiding of the kernel quotient. -/
@[instance_reducible]
def kernelBraided [BraidedCategory C] : BraidedCategory Q :=
  CategoryTheory.Quotient.braidedOfWhiskerStable (stable := kernel_whiskerStable L) L.homRel

/-- The induced functor to the target. -/
abbrev kernelLift : Q ⥤ D := CategoryTheory.Quotient.lift L.homRel L (fun _ _ _ _ h => h)

/-- A map vanishes in the quotient iff the functor kills it. -/
theorem kernel_map_eq_zero_iff {X Y : C} (f : X ⟶ Y) : (q).map f = 0 ↔ L.map f = 0 := by
  rw [← (q).map_zero X Y, CategoryTheory.Quotient.functor_map_eq_iff]
  change L.map f = L.map 0 ↔ _
  rw [L.map_zero]

section Dagger

variable (dC : MonoidalDagger C) (dD : MonoidalDagger D)
  (hL : ∀ {X Y : C} (f : X ⟶ Y), L.map (dC.adjoint f) = dD.adjoint (L.map f))

include hL in
theorem kernel_adjoint {X Y : C} {f g : X ⟶ Y} (h : L.homRel f g) :
    L.homRel (dC.adjoint f) (dC.adjoint g) := by
  change L.map (dC.adjoint f) = L.map (dC.adjoint g)
  rw [hL, hL, show L.map f = L.map g from h]

def kernelAdjoint {X Y : Q} (f : X ⟶ Y) : Y ⟶ X :=
  Quot.liftOn f (fun g => (q).map (dC.adjoint g)) (by
    intro f g rel
    apply CategoryTheory.Quotient.sound
    exact kernel_adjoint L dC dD hL ((HomRel.compClosure_iff_self L.homRel f g).mp rel))

theorem kernelAdjoint_map {X Y : C} (f : X ⟶ Y) :
    kernelAdjoint L dC dD hL ((q).map f) = (q).map (dC.adjoint f) := rfl

/-- The dagger of the kernel quotient. -/
def kernelComplexDagger : ComplexDagger Q where
  adjoint :=
    { toFun := kernelAdjoint L dC dD hL
      map_add' := by
        intro f g
        obtain ⟨f, rfl⟩ := (q).map_surjective f
        obtain ⟨g, rfl⟩ := (q).map_surjective g
        simp only [← (q).map_add, kernelAdjoint_map, map_add]
      map_smul' := by
        intro c f
        obtain ⟨f, rfl⟩ := (q).map_surjective f
        simp only [← (q).map_smul, kernelAdjoint_map, map_smulₛₗ] }
  adjoint_adjoint := by
    intro X Y f
    obtain ⟨f, rfl⟩ := (q).map_surjective f
    change kernelAdjoint L dC dD hL (kernelAdjoint L dC dD hL ((q).map f)) = (q).map f
    rw [kernelAdjoint_map, kernelAdjoint_map, dC.adjoint_adjoint]
  adjoint_comp := by
    intro X Y Z f g
    obtain ⟨f, rfl⟩ := (q).map_surjective f
    obtain ⟨g, rfl⟩ := (q).map_surjective g
    change kernelAdjoint L dC dD hL ((q).map f ≫ (q).map g) =
      kernelAdjoint L dC dD hL ((q).map g) ≫ kernelAdjoint L dC dD hL ((q).map f)
    simp only [← (q).map_comp, kernelAdjoint_map, dC.adjoint_comp]
  adjoint_id X := by
    change kernelAdjoint L dC dD hL ((q).map (𝟙 X.as)) = (q).map (𝟙 X.as)
    rw [kernelAdjoint_map, dC.adjoint_id]

/-- The adjoint on the kernel quotient of the image of an arrow is the image of its adjoint. -/
@[simp]
theorem kernelAdjoint_quotient_map {X Y : C} (f : X ⟶ Y) :
    (kernelComplexDagger L dC dD hL).adjoint ((q).map f) = (q).map (dC.adjoint f) := rfl

/-- The monoidal dagger of the kernel quotient. -/
def kernelMonoidalDagger : MonoidalDagger Q where
  toComplexDagger := kernelComplexDagger L dC dD hL
  adjoint_whiskerLeft := by
    intro W X Y f
    obtain ⟨f, rfl⟩ := (q).map_surjective f
    change (kernelComplexDagger L dC dD hL).adjoint ((q).obj W.as ◁ (q).map f) =
      (q).obj W.as ◁ (kernelComplexDagger L dC dD hL).adjoint ((q).map f)
    simp only [CategoryTheory.Quotient.quotient_whiskerLeft_map, kernelAdjoint_quotient_map]
    change (q).map (dC.adjoint (W.as ◁ f)) = (q).map (W.as ◁ dC.adjoint f)
    rw [dC.adjoint_whiskerLeft]
  adjoint_whiskerRight := by
    intro X Y f W
    obtain ⟨f, rfl⟩ := (q).map_surjective f
    change (kernelComplexDagger L dC dD hL).adjoint ((q).map f ▷ (q).obj W.as) =
      (kernelComplexDagger L dC dD hL).adjoint ((q).map f) ▷ (q).obj W.as
    simp only [CategoryTheory.Quotient.quotient_map_whiskerRight, kernelAdjoint_quotient_map]
    change (q).map (dC.adjoint (f ▷ W.as)) = (q).map (dC.adjoint f ▷ W.as)
    rw [dC.adjoint_whiskerRight]
  adjoint_associator X Y Z := by
    change (q).map (dC.adjoint (α_ X.as Y.as Z.as).hom) = (q).map (α_ X.as Y.as Z.as).inv
    rw [dC.adjoint_associator]
  adjoint_leftUnitor X := by
    change (q).map (dC.adjoint (λ_ X.as).hom) = (q).map (λ_ X.as).inv
    rw [dC.adjoint_leftUnitor]
  adjoint_rightUnitor X := by
    change (q).map (dC.adjoint (ρ_ X.as).hom) = (q).map (ρ_ X.as).inv
    rw [dC.adjoint_rightUnitor]

include hL in
/-- A nondegenerate target makes the kernel quotient nondegenerate. -/
theorem kernel_nondegenerate
    (nondeg : ∀ {X Y : D} (f : X ⟶ Y), f ≫ dD.adjoint f = 0 → f = 0)
    {X Y : Q} (f : X ⟶ Y) (h : f ≫ (kernelComplexDagger L dC dD hL).adjoint f = 0) : f = 0 := by
  obtain ⟨f, rfl⟩ := (q).map_surjective f
  rw [kernelAdjoint_quotient_map, ← (q).map_comp, kernel_map_eq_zero_iff, L.map_comp, hL] at h
  rw [kernel_map_eq_zero_iff]
  exact nondeg _ h

end Dagger

end SymPlGH.ComplexDagger
