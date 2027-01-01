module

public import SymPlGH.Core.Matrix.MatrixEnvelopeLinear
public import SymPlGH.Evaluation.Odd.Detectors.EnvelopeDagger
public import SymPlGH.Decision.Spaces.Pair.BimFunctorComp

/-!
# Strong monoidal functors on matrix envelopes

See Sections 44 and 43 (the target is
closed under sums).

An additive strong monoidal functor `Φ : C ⥤ D` induces Mathlib's functor `Φ.mapMat_` on the matrix
envelopes, entrywise. For the routed monoidal structure of the envelopes it is strong monoidal
(`MatrixEnvelope.mapMatCoreMonoidal`): the tensor comparison at `(X, Y)` is diagonal on the paired
addresses with the comparisons of `Φ` as entries, and every law holds entry by entry. If `Φ` is
`ℂ`-linear, kills no nonzero arrow, commutes with the daggers and has unitary comparisons, so does
`Φ.mapMat_` for the envelope daggers (`Envelope.mapMat_map_adjoint`, `Envelope.mapMat_μ_unitary`,
`Envelope.mapMat_ε_unitary`). Hence a realization of the envelope of `D` in bimodules composes with
`Φ.mapMat_` to a realization of the envelope of `C` (`BimFunctor.envelopeComp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.MatrixEnvelope

open CategoryTheory MonoidalCategory Limits
open scoped Classical

universe u v u'

section Route

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Routed maps with equal addresses and equal entries are equal. -/
theorem route_heq_congr {X Y : Mat_ C} (e r : X.ι ≃ Y.ι)
    (f : ∀ i, X.X i ⟶ Y.X (e i)) (g : ∀ i, X.X i ⟶ Y.X (r i))
    (addresses : e = r) (entries : ∀ i, HEq (f i) (g i)) : route e f = route r g := by
  subst r
  exact congrArg (route e) (funext fun i => eq_of_heq (entries i))

variable {D : Type u'} [Category.{v} D] [Preadditive D] (Φ : C ⥤ D) [Φ.Additive]

/-- The image of a routed map is routed, with the images of the entries. -/
theorem mapMat_route {X Y : Mat_ C} (e : X.ι ≃ Y.ι) (f : ∀ i, X.X i ⟶ Y.X (e i)) :
    Φ.mapMat_.map (route e f) =
      route (X := Φ.mapMat_.obj X) (Y := Φ.mapMat_.obj Y) e (fun i => Φ.map (f i)) := by
  apply Mat_.hom_ext
  intro i j
  change Φ.map (route e f i j) = route (X := Φ.mapMat_.obj X) (Y := Φ.mapMat_.obj Y) e _ i j
  by_cases h : e i = j
  · subst h
    rw [route_apply]
    exact (route_apply (X := Φ.mapMat_.obj X) (Y := Φ.mapMat_.obj Y) e (fun i => Φ.map (f i)) i).symm
  · rw [route_apply_other e f i j h, Φ.map_zero]
    exact (route_apply_other (X := Φ.mapMat_.obj X) (Y := Φ.mapMat_.obj Y) e _ i j h).symm

/-- `Φ.mapMat_` is an additive functor. -/
instance mapMat_additive : Φ.mapMat_.Additive where
  map_add {_ _ f g} := Mat_.hom_ext _ _ fun i j => Φ.map_add (f := f i j) (g := g i j)

/-- `Φ.mapMat_` is a `ℂ`-linear functor. -/
instance mapMat_linear [Linear ℂ C] [Linear ℂ D] [Φ.Linear ℂ] : Φ.mapMat_.Linear ℂ where
  map_smul {_ _} f c := Mat_.hom_ext _ _ fun i j => Functor.map_smul Φ c (f i j)

end Route

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
variable {D : Type u'} [Category.{v} D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
variable (Φ : C ⥤ D) [Φ.Additive] [Φ.Monoidal]

/-- The tensor comparison of the induced functor: diagonal, with the comparisons of `Φ`. -/
def mapMatμIso (X Y : Mat_ C) : Φ.mapMat_.obj X ⊗ Φ.mapMat_.obj Y ≅ Φ.mapMat_.obj (X ⊗ Y) :=
  routeIso (X := Φ.mapMat_.obj X ⊗ Φ.mapMat_.obj Y) (Y := Φ.mapMat_.obj (X ⊗ Y)) (Equiv.refl _)
    (fun i => Functor.Monoidal.μIso Φ (X.X i.1) (Y.X i.2))

/-- The unit comparison of the induced functor. -/
def mapMatεIso : 𝟙_ (Mat_ D) ≅ Φ.mapMat_.obj (𝟙_ (Mat_ C)) :=
  routeIso (X := 𝟙_ (Mat_ D)) (Y := Φ.mapMat_.obj (𝟙_ (Mat_ C))) (Equiv.refl Unit)
    (fun _ => Functor.Monoidal.εIso Φ)

/-- The matrix extension sends tensor products of maps to tensor products between the tensorators. -/
theorem mapMat_tensorHom {X Y Z W : Mat_ C} (f : X ⟶ Y) (g : Z ⟶ W) :
    Φ.mapMat_.map (f ⊗ₘ g) = (mapMatμIso Φ X Z).inv ≫ (Φ.mapMat_.map f ⊗ₘ Φ.mapMat_.map g) ≫
      (mapMatμIso Φ Y W).hom := by
  rw [Iso.eq_inv_comp]
  apply Mat_.hom_ext
  rintro ⟨i, k⟩ ⟨j, l⟩
  change (route (X := Φ.mapMat_.obj X ⊗ Φ.mapMat_.obj Z) (Y := Φ.mapMat_.obj (X ⊗ Z)) (Equiv.refl _)
      (fun i => (Functor.Monoidal.μIso Φ (X.X i.1) (Z.X i.2)).hom) ≫ Φ.mapMat_.map (f ⊗ₘ g)) (i, k) (j, l) =
    ((Φ.mapMat_.map f ⊗ₘ Φ.mapMat_.map g) ≫ route (X := Φ.mapMat_.obj Y ⊗ Φ.mapMat_.obj W)
      (Y := Φ.mapMat_.obj (Y ⊗ W)) (Equiv.refl _)
      (fun i => (Functor.Monoidal.μIso Φ (Y.X i.1) (W.X i.2)).hom)) (i, k) (j, l)
  rw [route_comp]
  erw [comp_route (X := Φ.mapMat_.obj X ⊗ Φ.mapMat_.obj Z) (Y := Φ.mapMat_.obj Y ⊗ Φ.mapMat_.obj W)
    (Z := Φ.mapMat_.obj (Y ⊗ W)) (Equiv.refl _) _ _ (i, k) (j, l)]
  change Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (f i j ⊗ₘ g k l) =
    (Φ.map (f i j) ⊗ₘ Φ.map (g k l)) ≫ Functor.LaxMonoidal.μ Φ _ _
  exact (Functor.LaxMonoidal.μ_natural Φ (f i j) (g k l)).symm

/-- The matrix extension preserves identities. -/
theorem mapMat_id (X : Mat_ C) : Φ.mapMat_.map (𝟙 X) = 𝟙 (Φ.mapMat_.obj X) := Φ.mapMat_.map_id X

/-- **The induced functor on the matrix envelopes is strong monoidal.** -/
def mapMatCoreMonoidal : Φ.mapMat_.CoreMonoidal where
  εIso := mapMatεIso Φ
  μIso := mapMatμIso Φ
  μIso_hom_natural_left f X := by
    change (Φ.mapMat_.map f ⊗ₘ 𝟙 (Φ.mapMat_.obj X)) ≫ _ = _ ≫ Φ.mapMat_.map (f ⊗ₘ 𝟙 X)
    rw [mapMat_tensorHom, mapMat_id, Iso.hom_inv_id_assoc]
  μIso_hom_natural_right X f := by
    change (𝟙 (Φ.mapMat_.obj X) ⊗ₘ Φ.mapMat_.map f) ≫ _ = _ ≫ Φ.mapMat_.map (𝟙 X ⊗ₘ f)
    rw [mapMat_tensorHom, mapMat_id, Iso.hom_inv_id_assoc]
  associativity X Y Z := by
    change tensorHom (mapMatμIso Φ X Y).hom (𝟙 (Φ.mapMat_.obj Z)) ≫ (mapMatμIso Φ (X ⊗ Y) Z).hom ≫
        Φ.mapMat_.map (route (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ (Y ⊗ Z)) (Equiv.prodAssoc X.ι Y.ι Z.ι)
          (fun i => (α_ (X.X i.1.1) (Y.X i.1.2) (Z.X i.2)).hom)) =
      route (X := (Φ.mapMat_.obj X ⊗ Φ.mapMat_.obj Y) ⊗ Φ.mapMat_.obj Z)
          (Y := Φ.mapMat_.obj X ⊗ (Φ.mapMat_.obj Y ⊗ Φ.mapMat_.obj Z)) (Equiv.prodAssoc X.ι Y.ι Z.ι)
          (fun i => (α_ (Φ.obj (X.X i.1.1)) (Φ.obj (Y.X i.1.2)) (Φ.obj (Z.X i.2))).hom) ≫
        tensorHom (𝟙 (Φ.mapMat_.obj X)) (mapMatμIso Φ Y Z).hom ≫ (mapMatμIso Φ X (Y ⊗ Z)).hom
    unfold mapMatμIso routeIso
    rw [mapMat_route, ← route_refl (Φ.mapMat_.obj Z), ← route_refl (Φ.mapMat_.obj X), tensorHom_route,
      tensorHom_route, route_trans, route_trans, route_trans, route_trans]
    refine route_heq_congr _ _ _ _ ?_ ?_
    · apply Equiv.ext
      rintro ⟨⟨x, y⟩, z⟩
      rfl
    · rintro ⟨⟨x, y⟩, z⟩
      apply heq_of_eq
      have h := Functor.LaxMonoidal.associativity Φ (X.X x) (Y.X y) (Z.X z)
      rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom] at h
      exact h
  left_unitality X := by
    change route (X := 𝟙_ (Mat_ D) ⊗ Φ.mapMat_.obj X) (Y := Φ.mapMat_.obj X) (Equiv.uniqueProd X.ι Unit)
        (fun i => (λ_ (Φ.obj (X.X i.2))).hom) =
      tensorHom (mapMatεIso Φ).hom (𝟙 (Φ.mapMat_.obj X)) ≫ (mapMatμIso Φ (𝟙_ (Mat_ C)) X).hom ≫
        Φ.mapMat_.map (route (X := 𝟙_ (Mat_ C) ⊗ X) (Y := X) (Equiv.uniqueProd X.ι Unit)
          (fun i => (λ_ (X.X i.2)).hom))
    unfold mapMatμIso mapMatεIso routeIso
    rw [mapMat_route, ← route_refl (Φ.mapMat_.obj X), tensorHom_route, route_trans, route_trans]
    refine route_heq_congr _ _ _ _ ?_ ?_
    · apply Equiv.ext
      rintro ⟨u, x⟩
      rfl
    · rintro ⟨u, x⟩
      apply heq_of_eq
      have h := Functor.LaxMonoidal.left_unitality Φ (X.X x)
      rw [← MonoidalCategory.tensorHom_id] at h
      exact h
  right_unitality X := by
    change route (X := Φ.mapMat_.obj X ⊗ 𝟙_ (Mat_ D)) (Y := Φ.mapMat_.obj X) (Equiv.prodUnique X.ι Unit)
        (fun i => (ρ_ (Φ.obj (X.X i.1))).hom) =
      tensorHom (𝟙 (Φ.mapMat_.obj X)) (mapMatεIso Φ).hom ≫ (mapMatμIso Φ X (𝟙_ (Mat_ C))).hom ≫
        Φ.mapMat_.map (route (X := X ⊗ 𝟙_ (Mat_ C)) (Y := X) (Equiv.prodUnique X.ι Unit)
          (fun i => (ρ_ (X.X i.1)).hom))
    unfold mapMatμIso mapMatεIso routeIso
    rw [mapMat_route, ← route_refl (Φ.mapMat_.obj X), tensorHom_route, route_trans, route_trans]
    refine route_heq_congr _ _ _ _ ?_ ?_
    · apply Equiv.ext
      rintro ⟨x, u⟩
      rfl
    · rintro ⟨x, u⟩
      apply heq_of_eq
      have h := Functor.LaxMonoidal.right_unitality Φ (X.X x)
      rw [← MonoidalCategory.id_tensorHom] at h
      exact h

/-- `Φ.mapMat_` is a monoidal functor. -/
instance mapMatMonoidal : Φ.mapMat_.Monoidal := (mapMatCoreMonoidal Φ).toMonoidal

end SymPlGH.MatrixEnvelope

namespace SymPlGH.Evaluation.Odd.Detectors.Envelope

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope
open scoped Classical

universe u v u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
variable {D : Type u'} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] {dD : MonoidalDagger D}
variable (Φ : C ⥤ D) [Φ.Additive] [Φ.Monoidal]

end SymPlGH.Evaluation.Odd.Detectors.Envelope

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Chains

universe u v u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
variable {D : Type u'} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] {dD : MonoidalDagger D}
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

end SymPlGH.Decision.Spaces.Pair
