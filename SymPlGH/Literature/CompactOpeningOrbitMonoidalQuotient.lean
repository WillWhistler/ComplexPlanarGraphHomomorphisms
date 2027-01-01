module

public import SymPlGH.Core.MonoidalCategoryQuotient
public import SymPlGH.Literature.CompactOpeningOrbitQuotient
public import SymPlGH.Literature.CompactOpeningInvertibleUnitAction

/-!
# Tensor and dagger descent for the closed orbit quotient

The selected ideal is preserved by left whiskering and by right whiskering
through a finite resolution using the passing labels. This descends the
tensor, associator and unitors. Stability of the closed ideal under the
adjoint gives the quotient dagger.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (J : Submodule ℂ (𝟙_ C ⟶ 𝟙_ C))

section Whiskering

variable [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C, ContinuousAdd (X ⟶ Y)]
  [∀ X Y : C, ContinuousConstSMul ℂ (X ⟶ Y)]

/-- Finite resolutions in passing labels supply both whiskering laws of
the closed orbit relation. -/
theorem closedOrbitWhiskerStable_of_resolutions [Congruence (closedOrbitRel J)]
    (left : ∀ (W : C) {X Y : C}, Continuous (fun f : X ⟶ Y => W ◁ f))
    (right : ∀ (W : C) {X Y : C}, Continuous (fun f : X ⟶ Y => f ▷ W))
    (resolve : ∀ W : C, ∃ (n : ℕ) (L : Fin n → C) (p : ∀ i, W ⟶ L i) (e : ∀ i, L i ⟶ W),
      (∑ i, p i ≫ e i) = 𝟙 W ∧ ∀ i, PassesUnitIdeal J (L i)) :
    CategoryTheory.Quotient.WhiskerStable (closedOrbitRel J) where
  left := by
    intro W X Y f g h
    exact closedOrbitRel_leftWhisker J W f g (left W) h
  right := by
    intro W X Y f g h
    obtain ⟨n, L, p, e, total, passes⟩ := resolve W
    exact closedOrbitRel_rightWhisker J W L p e total passes f g (right W) h

end Whiskering

section AdjointIdeal

variable (D : MonoidalDagger C)

/-- The unit ideal is closed under adjoints. -/
theorem unitIdealHom_adjoint
    (unitAdjoint : ∀ {u : 𝟙_ C ⟶ 𝟙_ C}, u ∈ J → D.adjoint u ∈ J)
    {X Y : C} {f : X ⟶ Y} (hf : f ∈ unitIdealHom J X Y) :
    D.adjoint f ∈ unitIdealHom J Y X := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, u, hu, rfl⟩ := hf
    rw [D.adjoint_comp, rightUnitEnd_adjoint D, rightUnitEnd_natural]
    exact comp_rightUnitEnd_mem J _ (unitAdjoint hu)
  | zero => simp
  | add f g _ _ hf hg =>
    rw [map_add]
    exact Submodule.add_mem _ hf hg
  | smul c f _ hf =>
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ hf

variable [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C, ContinuousAdd (X ⟶ Y)]
  [∀ X Y : C, ContinuousConstSMul ℂ (X ⟶ Y)]

/-- A star-stable scalar ideal gives a dagger-stable closed Hom ideal
whenever the adjoint on each ambient Hom space is continuous. -/
theorem closedUnitIdealHom_adjoint
    (unitAdjoint : ∀ {u : 𝟙_ C ⟶ 𝟙_ C}, u ∈ J → D.adjoint u ∈ J)
    {X Y : C} (continuousAdjoint : Continuous (fun f : X ⟶ Y => D.adjoint f))
    {f : X ⟶ Y} (hf : f ∈ closedUnitIdealHom J X Y) :
    D.adjoint f ∈ closedUnitIdealHom J Y X :=
  (Set.MapsTo.closure (fun _ h => unitIdealHom_adjoint J D unitAdjoint h) continuousAdjoint) hf

end AdjointIdeal

section OrbitScalarAdjoint

variable {A Spectrum : Type*} [Group A] [TopologicalSpace Spectrum] [MulAction A Spectrum]

/-- The scalar orbit ideal is dagger stable in a star-preserving spectrum chart. -/
theorem orbitScalarIdeal_adjoint (D : MonoidalDagger C)
    (chart : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[ℂ] C(Spectrum, ℂ)) (y : Spectrum)
    (starChart : ∀ u, chart (D.adjoint u) = star (chart u))
    {u : 𝟙_ C ⟶ 𝟙_ C} (hu : u ∈ orbitScalarIdeal (A := A) chart y) :
    D.adjoint u ∈ orbitScalarIdeal (A := A) chart y := by
  rw [mem_orbitScalarIdeal] at hu ⊢
  rw [starChart]
  exact orbitIdeal_star_closed y hu

end OrbitScalarAdjoint

variable [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C, ContinuousAdd (X ⟶ Y)]
  [∀ X Y : C, ContinuousConstSMul ℂ (X ⟶ Y)]

variable [Congruence (closedOrbitRel J)]

local notation "Q" => CategoryTheory.Quotient (closedOrbitRel J)
local notation "q" => CategoryTheory.Quotient.functor (closedOrbitRel J)

variable [stable : CategoryTheory.Quotient.WhiskerStable (closedOrbitRel J)]

/-- The monoidal structure on the quotient by the closed orbit ideal. -/
@[instance_reducible]
def closedOrbitMonoidal : MonoidalCategory Q :=
  CategoryTheory.Quotient.monoidalOfWhiskerStable (closedOrbitRel J) stable

local instance : MonoidalCategory Q := closedOrbitMonoidal J

/-- The closed orbit quotient is monoidal preadditive. -/
theorem closed_orbit_monoidal_preadditive : MonoidalPreadditive Q :=
  CategoryTheory.Quotient.monoidal_preadditive_of_whisker_stable (closedOrbitRel J)

local instance : MonoidalPreadditive Q := closed_orbit_monoidal_preadditive J

/-- The closed orbit quotient is monoidal linear over `ℂ`. -/
theorem closed_orbit_monoidal_linear : MonoidalLinear ℂ Q :=
  CategoryTheory.Quotient.monoidal_linear_of_whisker_stable (closedOrbitRel J) ℂ

/-- The closed-orbit projection preserves the tensor with identity comparisons. -/
@[instance_reducible]
def closedOrbitProjectionMonoidal : (q).Monoidal :=
  CategoryTheory.Quotient.functorMonoidalOfWhiskerStable (closedOrbitRel J)

section Dagger

variable (D : MonoidalDagger C)
variable (adjointStable : ∀ {X Y : C} {f : X ⟶ Y}, f ∈ closedUnitIdealHom J X Y →
  D.adjoint f ∈ closedUnitIdealHom J Y X)

def orbitAdjoint {X Y : Q} (f : X ⟶ Y) : Y ⟶ X :=
  Quot.liftOn f (fun g => (q).map (D.adjoint g)) (by
    intro f g rel
    have same := (HomRel.compClosure_iff_self (closedOrbitRel J) f g).mp rel
    apply CategoryTheory.Quotient.sound
    change D.adjoint f - D.adjoint g ∈ closedUnitIdealHom J Y.as X.as
    rw [← map_sub]
    exact adjointStable same)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] stable in
theorem orbitAdjoint_map {X Y : C} (f : X ⟶ Y) :
    orbitAdjoint J D adjointStable ((q).map f) = (q).map (D.adjoint f) := rfl

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Congruence (closedOrbitRel J)] stable in
theorem CompactOpeningOrbitMonoidalQuotient.mapSurjective {X Y : Q} (f : X ⟶ Y) :
    ∃ g : X.as ⟶ Y.as, (q).map g = f :=
  (q).map_surjective f
open CompactOpeningOrbitMonoidalQuotient

/-- The quotient dagger for a dagger-stable closed orbit ideal. -/
def closedOrbitComplexDagger : ComplexDagger Q where
  adjoint :=
    { toFun := orbitAdjoint J D adjointStable
      map_add' := by
        intro f g
        obtain ⟨f, rfl⟩ := mapSurjective J f
        obtain ⟨g, rfl⟩ := mapSurjective J g
        simp only [← (q).map_add, orbitAdjoint_map, map_add]
      map_smul' := by
        intro c f
        obtain ⟨f, rfl⟩ := mapSurjective J f
        simp only [← (q).map_smul, orbitAdjoint_map, map_smulₛₗ] }
  adjoint_adjoint := by
    intro X Y f
    obtain ⟨f, rfl⟩ := mapSurjective J f
    change orbitAdjoint J D adjointStable (orbitAdjoint J D adjointStable ((q).map f)) = (q).map f
    rw [orbitAdjoint_map, orbitAdjoint_map, D.adjoint_adjoint]
  adjoint_comp := by
    intro X Y Z f g
    obtain ⟨f, rfl⟩ := mapSurjective J f
    obtain ⟨g, rfl⟩ := mapSurjective J g
    change orbitAdjoint J D adjointStable ((q).map f ≫ (q).map g) =
      orbitAdjoint J D adjointStable ((q).map g) ≫ orbitAdjoint J D adjointStable ((q).map f)
    simp only [← (q).map_comp, orbitAdjoint_map, D.adjoint_comp]
  adjoint_id X := by
    change orbitAdjoint J D adjointStable ((q).map (𝟙 X.as)) = (q).map (𝟙 X.as)
    rw [orbitAdjoint_map, D.adjoint_id]

omit stable in
/-- The quotient functor preserves adjoints. -/
@[simp]
theorem closedOrbitAdjoint_map {X Y : C} (f : X ⟶ Y) :
    (closedOrbitComplexDagger J D adjointStable).adjoint ((q).map f) = (q).map (D.adjoint f) := rfl

/-- The monoidal dagger inherited by the closed-orbit quotient. -/
def closedOrbitMonoidalDagger : MonoidalDagger Q where
  toComplexDagger := closedOrbitComplexDagger J D adjointStable
  adjoint_whiskerLeft := by
    intro W X Y f
    obtain ⟨f, rfl⟩ := mapSurjective J f
    change (closedOrbitComplexDagger J D adjointStable).adjoint ((q).obj W.as ◁ (q).map f) =
      (q).obj W.as ◁ (closedOrbitComplexDagger J D adjointStable).adjoint ((q).map f)
    simp only [CategoryTheory.Quotient.quotient_whiskerLeft_map, closedOrbitAdjoint_map]
    change (q).map (D.adjoint (W.as ◁ f)) = (q).map (W.as ◁ D.adjoint f)
    rw [D.adjoint_whiskerLeft]
  adjoint_whiskerRight := by
    intro X Y f W
    obtain ⟨f, rfl⟩ := mapSurjective J f
    change (closedOrbitComplexDagger J D adjointStable).adjoint ((q).map f ▷ (q).obj W.as) =
      (closedOrbitComplexDagger J D adjointStable).adjoint ((q).map f) ▷ (q).obj W.as
    simp only [CategoryTheory.Quotient.quotient_map_whiskerRight, closedOrbitAdjoint_map]
    change (q).map (D.adjoint (f ▷ W.as)) = (q).map (D.adjoint f ▷ W.as)
    rw [D.adjoint_whiskerRight]
  adjoint_associator X Y Z := by
    change (q).map (D.adjoint (α_ X.as Y.as Z.as).hom) = (q).map (α_ X.as Y.as Z.as).inv
    rw [D.adjoint_associator]
  adjoint_leftUnitor X := by
    change (q).map (D.adjoint (λ_ X.as).hom) = (q).map (λ_ X.as).inv
    rw [D.adjoint_leftUnitor]
  adjoint_rightUnitor X := by
    change (q).map (D.adjoint (ρ_ X.as).hom) = (q).map (ρ_ X.as).inv
    rw [D.adjoint_rightUnitor]


omit adjointStable in
/-- A continuous ambient dagger descends when the scalar ideal is dagger stable. -/
def closedOrbitMonoidalDaggerOfContinuity
    (unitAdjoint : ∀ {u : 𝟙_ C ⟶ 𝟙_ C}, u ∈ J → D.adjoint u ∈ J)
    (continuousAdjoint : ∀ {X Y : C}, Continuous (fun f : X ⟶ Y => D.adjoint f)) :
    MonoidalDagger Q :=
  closedOrbitMonoidalDagger J D (fun hf =>
    closedUnitIdealHom_adjoint J D unitAdjoint continuousAdjoint hf)

end Dagger

end SymPlGH.CompactOpening
