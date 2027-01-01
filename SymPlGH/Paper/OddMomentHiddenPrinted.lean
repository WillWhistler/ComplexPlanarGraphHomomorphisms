module

public import SymPlGH.Paper.OddMomentClosedDiagrams
public import SymPlGH.Literature.CompactOpeningCompletedCornerLabels
public import SymPlGH.Literature.CompactOpeningStructuralLabelFunctor

/-!
# The third clause of the lemma on the hidden structure, as printed

Let `C` be a calculus with a monoidal dagger `D`, completed by a tensor-contractive C⋆ norm `N`,
with all its projections adjoined and completed again (`completedProjectionNorm N`); this is the
enlarged calculus `ℛ`, and its algebra of closed diagrams is `HiddenClosedDiagrams D N`, the
endomorphisms of the unit wire of `ℛ`. The group of the isomorphism types of the invertible wires
of a calculus `B` (the calculus `𝒮⁺` of the second clause) is `InvertibleLabel B`; a functor `Ψ`
carries `B` into `ℛ`, a functor `ι` carries the calculus of the problem into `ℛ`, and a functor `κ`
carries the calculus of class maps into the calculus of the problem.

`HiddenStructurePrinted` states the third clause of Lemma 17.16 for these data: the closed
diagrams form a commutative algebra with an adjoint; it has a character nonnegative on the squares
`a*a` of the maps `a` from the unit wire; (HS2) the passage from `𝒮⁺` to `ℛ` is a linear monoidal
functor; (HS3) every map of an invertible wire `Y` of `𝒮⁺` to itself in `ℛ` is `ϑ ⊗ 1_Y` for
exactly one closed diagram `ϑ`, and `1_Y ⊗ ϑ = α_Y(ϑ) ⊗ 1_Y` for an automorphism `α_Y` respecting
the adjoint, depending on the isomorphism type of `Y` alone, with `Y ↦ α_Y` a homomorphism; the
orbits of the characters under `χ ↦ χ ∘ α_Y` are finite; a closed diagram of the calculus of
the problem that is a number has that value at every character; and every closed diagram of class
maps is a number, with that value at every character.

`hiddenStructurePrinted` proves it for a selected orbit of `ℛ` over `InvertibleLabel B`.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory CategoryTheory.Idempotents SymPlGH.CompactOpening
  SymPlGH.ComplexDagger WeakDual
open scoped ComplexOrder

universe u v uB vB uP vP uQ vQ

section TensorInverseIso

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A tensor inverse of an object is one of every object isomorphic to it. -/
def tensorInverseOfIso {W Z : C} (i : W ≅ Z) (k : TensorInverse Z) : TensorInverse W where
  inverse := k.inverse
  tensorInverseIso := (i ⊗ᵢ Iso.refl k.inverse) ≪≫ k.tensorInverseIso
  inverseTensorIso := (Iso.refl k.inverse ⊗ᵢ i) ≪≫ k.inverseTensorIso

end TensorInverseIso

section KaroubiLinear

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  {P : Type uP} [Category.{vP} P] [Preadditive P] [Linear ℂ P] (H : C ⥤ P) [H.Additive] [H.Linear ℂ]

/-- The lift of a linear functor to the idempotent completions is linear. -/
theorem karoubi_lift_linear :
    letI := karoubiLinear ℂ (C := C)
    letI := karoubiLinear ℂ (C := P)
    (SymPlGH.IdempotentCompletion.liftFunctor H).Linear ℂ :=
  letI := karoubiLinear ℂ (C := C)
  letI := karoubiLinear ℂ (C := P)
  { map_smul := by
      intro X Y f r
      apply Karoubi.hom_ext
      exact H.map_smul r f.f }

end KaroubiLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (D : MonoidalDagger C) (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

local instance hiddenCompletedMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
local instance hiddenCompletedPreadditive : MonoidalPreadditive N.Completed :=
  N.monoidal_completed_preadditive
local instance hiddenCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
local instance hiddenKaroubiLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
local instance hiddenKaroubiMonoidal : MonoidalCategory (Karoubi N.Completed) :=
  IdempotentCompletion.monoidal
local instance hiddenKaroubiPreadditive : MonoidalPreadditive (Karoubi N.Completed) :=
  karoubi_monoidal_preadditive
local instance hiddenKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) :=
  karoubi_monoidal_linear
local instance hiddenSourceKaroubiLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
local instance hiddenSourceKaroubiMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal
local instance hiddenProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (CStarNorm.monoidalDaggerCompleted D N T)

local notation "M" => completedProjectionNorm N

local instance hiddenProjectionContractive : (M).TensorContractive :=
  completedProjectionNorm_tensorContractive D N
local instance hiddenEnlargedMonoidal : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (hiddenProjectionContractive D N)
local instance hiddenEnlargedPreadditive : MonoidalPreadditive (M).Completed :=
  (M).monoidal_completed_preadditive
local instance hiddenEnlargedLinear : MonoidalLinear ℂ (M).Completed := (M).monoidal_completed_linear
local instance hiddenProjectionFunctorMonoidal : (completedProjectionFunctor D N).Monoidal :=
  completedProjectionFunctorMonoidal D N

/-- **The algebra of closed diagrams of the enlarged calculus**: the maps of the unit wire of the
completion of the projections of the completed calculus to itself. -/
abbrev HiddenClosedDiagrams := End (𝟙_ (completedProjectionNorm N).Completed)

local instance hiddenClosedDiagramsAlgebra : CommCStarAlgebra (HiddenClosedDiagrams D N) :=
  completedUnitAlgebra (M)

/-- The functor from the calculus with its projections into the enlarged calculus is linear. -/
theorem completedProjectionFunctor_linear : (completedProjectionFunctor D N).Linear ℂ := by
  letI := karoubi_lift_linear N.toCompleted
  letI : (SymPlGH.IdempotentCompletion.liftFunctor N.toCompleted).Additive :=
    karoubi_lift_additive N.toCompleted
  letI : (N.completedProjectionEquivalence).inverse.Additive :=
    CStarNorm.completedProjectionEquivalence_inverseAdditive N
  exact inferInstanceAs ((SymPlGH.IdempotentCompletion.liftFunctor N.toCompleted ⋙
    (N.completedProjectionEquivalence).inverse ⋙ (M).toCompleted).Linear ℂ)

/-- The functor from the calculus with its projections into the enlarged calculus is additive. -/
theorem completedProjectionFunctor_additive : (completedProjectionFunctor D N).Additive := by
  letI : (SymPlGH.IdempotentCompletion.liftFunctor N.toCompleted).Additive :=
    karoubi_lift_additive N.toCompleted
  letI : (N.completedProjectionEquivalence).inverse.Additive :=
    CStarNorm.completedProjectionEquivalence_inverseAdditive N
  exact inferInstanceAs ((SymPlGH.IdempotentCompletion.liftFunctor N.toCompleted ⋙
    (N.completedProjectionEquivalence).inverse ⋙ (M).toCompleted).Additive)

variable {B : Type uB} [Category.{vB} B] [MonoidalCategory B] [Preadditive B] [Linear ℂ B]
  (S : CompletedOrbitSelection (completedProjectionNorm N) (InvertibleLabel B)) (Ψ : B ⥤ Karoubi C)
  {P : Type uP} [Category.{vP} P] [MonoidalCategory P] [Preadditive P] [Linear ℂ P]
  (ι : P ⥤ Karoubi C) [ι.Monoidal]
  {Q : Type uQ} [Category.{vQ} Q] [MonoidalCategory Q] [Preadditive Q] [Linear ℂ Q]
  (κ : Q ⥤ P) [κ.Monoidal]

/-- A number of a calculus carried into the enlarged calculus by a linear monoidal functor has that
value at every character. -/
theorem character_number {X : Type*} [Category X] [MonoidalCategory X] [Preadditive X]
    [Linear ℂ X] (Φ : X ⥤ (M).Completed) [Φ.Monoidal] [Φ.Linear ℂ] (z : ℂ)
    (χ : characterSpace ℂ (HiddenClosedDiagrams D N)) :
    χ (End.of ((Functor.Monoidal.εIso Φ).hom ≫ Φ.map (z • 𝟙 (𝟙_ X)) ≫ (Functor.Monoidal.εIso Φ).inv)) = z := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    Iso.hom_inv_id]
  change χ (z • (1 : HiddenClosedDiagrams D N)) = z
  rw [map_smul, map_one, smul_eq_mul, mul_one]

/-- **Lemma 17.16(c), as printed**, for the enlarged calculus `(completedProjectionNorm N).Completed`
with the algebra `HiddenClosedDiagrams D N` of its closed diagrams, the group of the invertible wires of `B`,
the functor `Ψ` from `B` and the functor `ι` from the
calculus of the problem, and the functor `κ` from the calculus of class maps into it. -/
structure HiddenStructurePrinted : Prop where
  /-- The closed diagrams commute. -/
  comm : ∀ u v : HiddenClosedDiagrams D N, u * v = v * u
  /-- The adjoint of the algebra of closed diagrams is the adjoint of the enlarged calculus. -/
  star_eq_adjoint : ∀ z : HiddenClosedDiagrams D N, (star z).asHom = (M).dagger.adjoint z.asHom
  /-- There is a character nonnegative on the squares `a*a` of the maps `a` from the unit wire. -/
  exists_character : ∃ χ : characterSpace ℂ (HiddenClosedDiagrams D N),
    ∀ (Y : (M).Completed) (a : 𝟙_ (M).Completed ⟶ Y), 0 ≤ χ (End.of (a ≫ (M).dagger.adjoint a))
  /-- The characters separate the closed diagrams. -/
  separate : ∀ u v : HiddenClosedDiagrams D N,
    (∀ χ : characterSpace ℂ (HiddenClosedDiagrams D N), χ u = χ v) → u = v
  /-- (HS2): the maps of `B` are carried into the enlarged calculus by a linear monoidal functor,
  so that every equation between them holds for their images. -/
  equations : Nonempty (Ψ ⋙ completedProjectionFunctor D N).Monoidal ∧
    (Ψ ⋙ completedProjectionFunctor D N).Additive ∧ (Ψ ⋙ completedProjectionFunctor D N).Linear ℂ
  /-- (HS3), first part: every map of an invertible wire `Y` to itself in the enlarged calculus is
  `ϑ ⊗ 1_Y` for exactly one closed diagram `ϑ`. -/
  endomorphisms : ∀ (a : InvertibleLabel B) (Y : B), toSkeleton Y = a.val →
    ∀ f : (Ψ ⋙ completedProjectionFunctor D N).obj Y ⟶ (Ψ ⋙ completedProjectionFunctor D N).obj Y,
      ∃! ϑ : HiddenClosedDiagrams D N, f = leftUnitEnd ((Ψ ⋙ completedProjectionFunctor D N).obj Y) ϑ.asHom
  /-- (HS3), second part, and the finite orbits: `1_Y ⊗ ϑ = α_Y(ϑ) ⊗ 1_Y` for automorphisms
  `α_Y` respecting the adjoint, depending on the class of `Y` alone, with `Y ↦ α_Y` a homomorphism;
  the orbits of the characters under `χ ↦ χ ∘ α_Y` are finite. -/
  action : ∃ α : InvertibleLabel B → (HiddenClosedDiagrams D N ≃⋆ₐ[ℂ] HiddenClosedDiagrams D N),
    (∀ (a : InvertibleLabel B) (Y : B), toSkeleton Y = a.val → ∀ ϑ : HiddenClosedDiagrams D N,
      rightUnitEnd ((Ψ ⋙ completedProjectionFunctor D N).obj Y) ϑ.asHom =
        leftUnitEnd ((Ψ ⋙ completedProjectionFunctor D N).obj Y) (α a ϑ).asHom) ∧
    (∀ ϑ, α 1 ϑ = ϑ) ∧ (∀ a b ϑ, α (a * b) ϑ = α a (α b ϑ)) ∧
    ∀ χ : characterSpace ℂ (HiddenClosedDiagrams D N),
      (Set.range fun a => CharacterSpace.compContinuousMap (α a).toStarAlgHom χ).Finite
  /-- A closed diagram of the calculus of the problem that is a number has that value at every
  character. -/
  value : ∀ (u : 𝟙_ P ⟶ 𝟙_ P) (z : ℂ), u = z • 𝟙 (𝟙_ P) →
    ∀ χ : characterSpace ℂ (HiddenClosedDiagrams D N),
      χ (End.of ((Functor.Monoidal.εIso (ι ⋙ completedProjectionFunctor D N)).hom ≫
        (ι ⋙ completedProjectionFunctor D N).map u ≫
          (Functor.Monoidal.εIso (ι ⋙ completedProjectionFunctor D N)).inv)) = z
  /-- Every closed diagram of class maps (of the calculus `Q` carried into the calculus of the
  problem by `κ`) is a number, and has that value at every character. -/
  class_value : ∀ u : 𝟙_ Q ⟶ 𝟙_ Q, ∃ z : ℂ, u = z • 𝟙 (𝟙_ Q) ∧
    ∀ χ : characterSpace ℂ (HiddenClosedDiagrams D N),
      χ (End.of ((Functor.Monoidal.εIso (κ ⋙ ι ⋙ completedProjectionFunctor D N)).hom ≫
        (κ ⋙ ι ⋙ completedProjectionFunctor D N).map u ≫
          (Functor.Monoidal.εIso (κ ⋙ ι ⋙ completedProjectionFunctor D N)).inv)) = z

variable {D N Ψ}

/-- The image of the representative of an invertible class, with the image of its tensor inverse. -/
def labelInverse [Ψ.Monoidal] (a : InvertibleLabel B) :
    TensorInverse ((Ψ ⋙ completedProjectionFunctor D N).obj a.obj) :=
  (InvertibleLabel.inverse a).map (Ψ ⋙ completedProjectionFunctor D N)

/-- The isomorphism of the image of a wire of a given invertible class with the image of the
representative of that class. -/
def labelIsoOfClass {a : InvertibleLabel B} {Y : B} (hY : toSkeleton Y = a.val) :
    (Ψ ⋙ completedProjectionFunctor D N).obj Y ≅ (Ψ ⋙ completedProjectionFunctor D N).obj a.obj :=
  (Ψ ⋙ completedProjectionFunctor D N).mapIso
      ((fromSkeletonToSkeletonIso Y).symm ≪≫ eqToIso (congrArg (fromSkeleton B).obj hY))

/-- The tensor inverse of the image of a wire of a given invertible class. -/
def labelInverseOfClass [Ψ.Monoidal] {a : InvertibleLabel B} {Y : B} (hY : toSkeleton Y = a.val) :
    TensorInverse ((Ψ ⋙ completedProjectionFunctor D N).obj Y) :=
  tensorInverseOfIso (labelIsoOfClass hY) (labelInverse a)

variable (D N Ψ)

include S in
/-- **Lemma 17.16(c), as printed** (`lemm:17.hidden`): for a selected orbit of the enlarged
calculus over the invertible wires of `B`, every map of the enlarged calculus being a square in the
sense of `squares`, and the closed diagrams of class maps being numbers, the algebra of closed
diagrams is commutative with an adjoint and has a character nonnegative on squares, (HS2) and (HS3)
hold, the orbits are finite, and closed diagrams that are numbers keep their value. -/
theorem hiddenStructurePrinted [Ψ.Monoidal] [Ψ.Additive] [Ψ.Linear ℂ] [ι.Additive] [ι.Linear ℂ] [κ.Linear ℂ]
    (numbers : ScalarSimple (𝟙_ Q))
    (squares : ∀ {X Y : (M).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (M).dagger.adjoint f = g ≫ (M).dagger.adjoint g)
    :
    HiddenStructurePrinted D N Ψ ι κ := by
  have starHom := completedUnit_star (M) S.dagger S.dagger_eq
  have adj : ∀ {X Y : (M).Completed} (f : X ⟶ Y), S.dagger.adjoint f = (M).dagger.adjoint f :=
    fun f => congrArg (fun d : ComplexDagger (M).Completed => d.adjoint f) S.dagger_eq
  let Tr : InvertibleLabel B → (HiddenClosedDiagrams D N ≃⋆ₐ[ℂ] HiddenClosedDiagrams D N) :=
    fun a => unitTransportStar S.dagger starHom (labelInverse (D := D) (N := N) (Ψ := Ψ) a)
  refine
    { comm := fun u v => unitEnd_mul_comm u v
      star_eq_adjoint := fun z => (starHom z).trans (adj z.asHom)
      exists_character := ⟨S.point, fun Y a => ?_⟩
      separate := fun u v h => End.ext (closedDiagram_ext_of_characters (M) u.asHom v.asHom h)
      equations := ?_
      endomorphisms := fun a Y hY f => ?_
      action := ⟨fun a => (Tr a).symm, fun a Y hY ϑ => ?_, fun ϑ => ?_, fun a b ϑ => ?_, fun χ => ?_⟩
      value := fun u z hu χ => ?_
      class_value := fun u => ?_ }
  · obtain ⟨g, hg⟩ := squares a
    rw [hg]
    have e : End.of (g ≫ (M).dagger.adjoint g) = star (End.of g) * End.of g := by
      apply End.ext
      change g ≫ (M).dagger.adjoint g = g ≫ (star (End.of g)).asHom
      rw [starHom, adj]
    rw [e, map_mul, map_star]
    exact star_mul_self_nonneg _
  · let := completedProjectionFunctor_additive D N
    let := completedProjectionFunctor_linear D N
    exact ⟨⟨inferInstance⟩, inferInstance, inferInstance⟩
  · have hb := leftUnitEnd_bijective (labelInverseOfClass (D := D) (N := N) (Ψ := Ψ) hY)
    obtain ⟨u, rfl⟩ := hb.2 f
    exact ⟨End.of u, rfl, fun ϑ hϑ => End.ext (hb.1 hϑ).symm⟩
  · have key := rightUnitEnd_unitTransport (labelInverseOfClass (D := D) (N := N) (Ψ := Ψ) hY) ((Tr a).symm ϑ).asHom
    have back : unitTransportLinear (labelInverseOfClass (D := D) (N := N) (Ψ := Ψ) hY) ((Tr a).symm ϑ).asHom = ϑ.asHom := by
      rw [unitTransportLinear_iso (labelInverseOfClass (D := D) (N := N) (Ψ := Ψ) hY)
        (labelInverse (D := D) (N := N) (Ψ := Ψ) a) (labelIsoOfClass (D := D) (N := N) (Ψ := Ψ) hY)]
      exact congrArg End.asHom ((Tr a).apply_symm_apply ϑ)
    rw [back] at key
    exact key
  · have one : Tr 1 = StarAlgEquiv.refl ℂ _ :=
      (unitTransportStar_iso S.dagger starHom (labelInverse (D := D) (N := N) (Ψ := Ψ) 1) TensorInverse.unit
        (InvertibleLabel.mappedUnitIso (Ψ ⋙ completedProjectionFunctor D N))).trans (unitTransportStar_unit S.dagger starHom)
    change (Tr 1).symm ϑ = ϑ
    rw [one]
    rfl
  · have mul : Tr (a * b) = (Tr a).trans (Tr b) :=
      (unitTransportStar_iso S.dagger starHom (labelInverse (D := D) (N := N) (Ψ := Ψ) (a * b))
        ((labelInverse (D := D) (N := N) (Ψ := Ψ) a).tensor (labelInverse (D := D) (N := N) (Ψ := Ψ) b))
        (Functor.Monoidal.μIso (Ψ ⋙ completedProjectionFunctor D N) a.obj b.obj ≪≫
          (Ψ ⋙ completedProjectionFunctor D N).mapIso (InvertibleLabel.tensorIso a b)).symm).trans
        (unitTransportStar_tensor S.dagger starHom (labelInverse (D := D) (N := N) (Ψ := Ψ) a)
          (labelInverse (D := D) (N := N) (Ψ := Ψ) b))
    change (Tr (a * b)).symm ϑ = (Tr a).symm ((Tr b).symm ϑ)
    rw [mul]
    rfl
  · have := S.finiteLabels
    exact Set.finite_range _
  · subst hu
    let := completedProjectionFunctor_linear D N
    exact character_number D N (ι ⋙ completedProjectionFunctor D N) z χ
  · let := completedProjectionFunctor_linear D N
    obtain ⟨z, rfl⟩ := numbers.scalar u
    exact ⟨z, rfl, fun χ => character_number D N (κ ⋙ ι ⋙ completedProjectionFunctor D N) z χ⟩

end SymPlGH.Paper.OddMoment
