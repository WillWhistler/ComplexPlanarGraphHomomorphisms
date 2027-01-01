module

public import SymPlGH.Evaluation.Symmetric.FermionBraidingIso
public import SymPlGH.Literature.CompactOpeningCompletedTensor

/-!
# Half-braidings pass to the completion of the Hom spaces

See Lemma 17.16: the half-braiding `c_(f,-)` of the fermion is natural for every morphism of `C_2`, on the completed
categories. The completion of the Hom spaces in a
tensor-contractive C⋆ norm has the same objects, and the tensor, the coherence isomorphisms and the dagger are the
extensions of the original ones. A half-braiding of an object is read through the inclusion
(`CStarNorm.completedHalfBraiding`): its naturality for completed arrows holds on the dense image of the inclusion
and both sides are continuous in the arrow. Unitarity, the centre condition of a square and the commutation of an
arrow with two half-braidings are carried by the inclusion (`completedHalfBraiding_unitary`,
`completedHalfBraiding_centre`, `completed_central`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.ComplexDagger.CStarNorm

open CategoryTheory MonoidalCategory UniformSpace
open SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {D : MonoidalDagger C} (N : CStarNorm D.toComplexDagger) [T : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance completedHalfBraidingMonoidal : MonoidalCategory N.Completed := N.monoidalCompleted T
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance completedHalfBraidingPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance completedHalfBraidingLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear

variable {X Y : C}

/-- The completion functor preserves tensor products of maps. -/
theorem toCompleted_tensorHom {X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    N.toCompleted.map f ⊗ₘ N.toCompleted.map g = N.toCompleted.map (f ⊗ₘ g) :=
  N.completedTensor_embed T f g

/-- **A half-braiding read in the completion of the Hom spaces.** -/
def completedHalfBraiding (b : HalfBraiding X) : HalfBraiding (N.toCompleted.obj X) where
  β U := N.toCompleted.mapIso (b.β (show C from U))
  monoidal U U' := by
    let u : C := U
    let u' : C := U'
    change N.embed (b.β (u ⊗ u')).hom = N.completedComp (N.embed (α_ X u u').inv)
      (N.completedComp (N.completedRight T u' (N.embed (b.β u).hom)) (N.completedComp (N.embed (α_ u X u').hom)
        (N.completedComp (N.completedLeft T u (N.embed (b.β u').hom)) (N.embed (α_ u u' X).inv))))
    simp only [completedLeft_embed, completedRight_embed, completedComp_embed, b.monoidal]
  naturality {U U'} f := by
    let u : C := U
    let u' : C := U'
    let f' : Completion (N.AlgebraicHom u u') := f
    change N.completedComp (N.completedLeft T X f') (N.embed (b.β u').hom) =
      N.completedComp (N.embed (b.β u).hom) (N.completedRight T X f')
    induction f' using Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih g =>
      change N.completedComp (N.completedLeft T X (N.embed (show u ⟶ u' from g))) (N.embed (b.β u').hom) =
        N.completedComp (N.embed (b.β u).hom) (N.completedRight T X (N.embed (show u ⟶ u' from g)))
      rw [N.completedLeft_embed T X (show u ⟶ u' from g), N.completedRight_embed T X (show u ⟶ u' from g),
        completedComp_embed, completedComp_embed, b.naturality]

/-- The dagger of the completion on embedded arrows. -/
theorem completed_adjoint_map (f : X ⟶ Y) :
    (monoidalDaggerCompleted D N T).adjoint (N.toCompleted.map f) = N.toCompleted.map (D.adjoint f) :=
  N.completedAdjoint_embed f

/-- **The completed half-braiding of a unitary half-braiding is unitary.** -/
theorem completedHalfBraiding_unitary (b : HalfBraiding X) (hb : ∀ U, D.adjoint (b.β U).hom = (b.β U).inv)
    (U : N.Completed) :
    (monoidalDaggerCompleted D N T).adjoint ((N.completedHalfBraiding b).β U).hom =
      ((N.completedHalfBraiding b).β U).inv := by
  let u : C := U
  change (monoidalDaggerCompleted D N T).adjoint (N.toCompleted.map (b.β u).hom) = N.toCompleted.map (b.β u).inv
  rw [completed_adjoint_map, hb]

/-- **An arrow commuting with two half-braidings commutes with their completions.** -/
theorem completed_central {b : HalfBraiding X} {b' : HalfBraiding Y} {g : X ⟶ Y}
    (hg : ∀ U, (g ▷ U) ≫ (b'.β U).hom = (b.β U).hom ≫ (U ◁ g)) (U : N.Completed) :
    (N.toCompleted.map g ▷ U) ≫ ((N.completedHalfBraiding b').β U).hom =
      ((N.completedHalfBraiding b).β U).hom ≫ (U ◁ N.toCompleted.map g) := by
  let u : C := U
  change N.completedComp (N.completedRight T u (N.embed g)) (N.embed (b'.β u).hom) =
    N.completedComp (N.embed (b.β u).hom) (N.completedLeft T u (N.embed g))
  simp only [completedLeft_embed, completedRight_embed, completedComp_embed, hg u]

/-- **The centre condition of a square passes to the completion.** -/
theorem completedHalfBraiding_centre {f : C} {b : HalfBraiding f} {e : f ⊗ f ⟶ 𝟙_ C} (h : CentreCondition b e) :
    CentreCondition (N.completedHalfBraiding b) (N.toCompleted.map e) := by
  intro U
  let u : C := U
  change N.completedComp (N.completedLeft T f (N.embed (b.β u).hom)) (N.completedComp (N.embed (α_ f u f).inv)
      (N.completedComp (N.completedRight T f (N.embed (b.β u).hom)) (N.completedComp (N.embed (α_ u f f).hom)
        (N.completedComp (N.completedLeft T u (N.embed e)) (N.embed (ρ_ u).hom))))) =
    N.completedComp (N.embed (α_ f f u).inv) (N.completedComp (N.completedRight T u (N.embed e)) (N.embed (λ_ u).hom))
  simp only [completedLeft_embed, completedRight_embed, completedComp_embed, h u]

end SymPlGH.ComplexDagger.CStarNorm
