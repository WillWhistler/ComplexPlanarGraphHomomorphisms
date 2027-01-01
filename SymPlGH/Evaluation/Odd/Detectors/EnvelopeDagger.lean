module

public import SymPlGH.Core.Matrix.MatrixEnvelopeLinear
public import SymPlGH.Tensor.Symmetry.DirectSum

/-!
# The dagger of finite orthogonal sums ((Section 44): sums and ranges are formal)

Section 44: the ambient category of the detectors has orthogonal sums, and the
adjoint extends to them. For a `ℂ`-linear monoidal dagger category `C`, the matrix envelope
`Mat_ C` (finite formal sums, monoidal structure `SymPlGH.MatrixEnvelope`) carries the
adjoint `f^*_{ji} = (f_{ij})^*` (`Envelope.monoidalDagger`): the reflection of each block with the
two summand addresses exchanged. Its tensor products, associators and unitors are routed sums of
the blocks of `C`, so the monoidal laws of the dagger follow blockwise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Envelope

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (d : MonoidalDagger C)

/-- Reflect each block and exchange the two summand addresses. -/
def adjointMat {X Y : Mat_ C} (f : X ⟶ Y) : Y ⟶ X := fun j i => d.adjoint (f i j)

/-- The entry of the adjoint matrix in the envelope at `(j, i)` is the adjoint of the entry at `(i,
    j)`. -/
@[simp] theorem adjointMat_apply {X Y : Mat_ C} (f : X ⟶ Y) (j : Y.ι) (i : X.ι) :
    adjointMat d f j i = d.adjoint (f i j) := rfl

/-- The adjoint of an identity in the matrix envelope is the identity. -/
theorem adjointMat_id (X : Mat_ C) : adjointMat d (𝟙 X) = 𝟙 X := by
  apply Mat_.hom_ext
  intro i j
  rw [adjointMat_apply]
  by_cases same : j = i
  · subst j
    rw [Mat_.id_apply_self]; exact d.adjoint_id _
  · rw [Mat_.id_apply_of_ne _ _ _ same, Mat_.id_apply_of_ne _ _ _ (Ne.symm same), map_zero]

/-- The dagger of the matrix envelope. -/
def complexDagger : ComplexDagger (Mat_ C) where
  adjoint :=
    { toFun := adjointMat d
      map_add' := fun f g => Mat_.hom_ext _ _ fun j i => map_add d.adjoint (f i j) (g i j)
      map_smul' := fun c f => Mat_.hom_ext _ _ fun j i => map_smulₛₗ d.adjoint c (f i j) }
  adjoint_adjoint f := Mat_.hom_ext _ _ fun i j => d.adjoint_adjoint (f i j)
  adjoint_comp f g := Mat_.hom_ext _ _ fun k i => by
    change d.adjoint (∑ j, f i j ≫ g j k) = ∑ j, d.adjoint (g j k) ≫ d.adjoint (f i j)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => d.adjoint_comp _ _
  adjoint_id X := adjointMat_id d X

/-- The adjoint of a route of unitaries is its inverse. -/
theorem adjoint_routeIso {X Y : Mat_ C} (e : X.ι ≃ Y.ι) (f : ∀ i, X.X i ≅ Y.X (e i))
    (unitary : ∀ i, d.adjoint (f i).hom = (f i).inv) :
    adjointMat d (routeIso e f).hom = (routeIso e f).inv := by
  apply (cancel_mono (routeIso e f).hom).mp
  rw [Iso.inv_hom_id]
  apply Mat_.hom_ext
  intro j j'
  obtain ⟨i, rfl⟩ := e.surjective j'
  change (adjointMat d (route e fun k => (f k).hom) ≫ route e fun k => (f k).hom) j (e i) = _
  rw [comp_route]
  change d.adjoint (route e (fun k => (f k).hom) i j) ≫ (f i).hom = _
  by_cases same : j = e i
  · subst j
    rw [route_apply, unitary, Iso.inv_hom_id, Mat_.id_apply_self]
  · rw [route_apply_other _ _ _ _ (Ne.symm same), map_zero, Limits.zero_comp,
      Mat_.id_apply_of_ne _ _ _ same]

/-- **The monoidal dagger of the matrix envelope.** -/
def monoidalDagger : MonoidalDagger (Mat_ C) where
  toComplexDagger := complexDagger d
  adjoint_whiskerLeft := by
    intro X Y Z f
    apply Mat_.hom_ext
    rintro ⟨i, p⟩ ⟨j, q⟩
    have h := congrFun (congrFun (adjointMat_id d X) i) j
    change d.adjoint ((𝟙 X : Mat_.Hom X X) j i) = (𝟙 X : Mat_.Hom X X) i j at h
    change d.adjoint ((𝟙 X : Mat_.Hom X X) j i ⊗ₘ f q p) =
      (𝟙 X : Mat_.Hom X X) i j ⊗ₘ d.adjoint (f q p)
    rw [SymPlGH.Tensor.Symmetry.adjoint_tensorHom', h]
  adjoint_whiskerRight := by
    intro X Y f Z
    apply Mat_.hom_ext
    rintro ⟨i, p⟩ ⟨j, q⟩
    have h := congrFun (congrFun (adjointMat_id d Z) p) q
    change d.adjoint ((𝟙 Z : Mat_.Hom Z Z) q p) = (𝟙 Z : Mat_.Hom Z Z) p q at h
    change d.adjoint (f j i ⊗ₘ (𝟙 Z : Mat_.Hom Z Z) q p) =
      d.adjoint (f j i) ⊗ₘ (𝟙 Z : Mat_.Hom Z Z) p q
    rw [SymPlGH.Tensor.Symmetry.adjoint_tensorHom', h]
  adjoint_associator X Y Z :=
    adjoint_routeIso d (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ (Y ⊗ Z)) (Equiv.prodAssoc X.ι Y.ι Z.ι)
      (fun i => α_ (X.X i.1.1) (Y.X i.1.2) (Z.X i.2)) (fun _ => d.adjoint_associator _ _ _)
  adjoint_leftUnitor X :=
    adjoint_routeIso d (X := (𝟙_ (Mat_ C)) ⊗ X) (Y := X) (Equiv.uniqueProd X.ι Unit)
      (fun i => λ_ (X.X i.2)) (fun _ => d.adjoint_leftUnitor _)
  adjoint_rightUnitor X :=
    adjoint_routeIso d (X := X ⊗ (𝟙_ (Mat_ C))) (Y := X) (Equiv.prodUnique X.ι Unit)
      (fun i => ρ_ (X.X i.1)) (fun _ => d.adjoint_rightUnitor _)

/-- Entries of the adjoint in the matrix envelope are the adjoints of the transposed entries. -/
@[simp] theorem monoidalDagger_adjoint_apply {X Y : Mat_ C} (f : X ⟶ Y) (j : Y.ι) (i : X.ι) :
    (monoidalDagger d).adjoint f j i = d.adjoint (f i j) := rfl

end SymPlGH.Evaluation.Odd.Detectors.Envelope
