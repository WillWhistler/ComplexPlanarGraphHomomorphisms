module

public import SymPlGH.Literature.CompactOpeningOrbitIdeal
public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Algebra.Star.StarAlgHom

/-!
# Unit actions of tensor-invertible objects

A tensor inverse makes both tensoring functors equivalences. Their
maps on unit endomorphisms become algebra equivalences after applying
the corresponding unitors. Comparing the two maps gives the unit
automorphism used to move a scalar across an invertible object.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two-sided tensor inverse data, given by actual isomorphisms. -/
structure TensorInverse (W : C) where
  inverse : C
  tensorInverseIso : W ⊗ inverse ≅ 𝟙_ C
  inverseTensorIso : inverse ⊗ W ≅ 𝟙_ C

namespace TensorInverse

variable {W Z : C} (h : TensorInverse W)

/-- Tensoring on the left by an invertible object is an equivalence. -/
def tensorLeftEquivalence : C ≌ C :=
  CategoryTheory.Equivalence.mk (tensorLeft W) (tensorLeft h.inverse)
    ((leftUnitorNatIso C).symm ≪≫ (tensoringLeft C).mapIso h.inverseTensorIso.symm ≪≫
      tensorLeftTensor h.inverse W)
    ((tensorLeftTensor W h.inverse).symm ≪≫ (tensoringLeft C).mapIso h.tensorInverseIso ≪≫
      leftUnitorNatIso C)

/-- Tensoring on the right by an invertible object is an equivalence. -/
def tensorRightEquivalence : C ≌ C :=
  CategoryTheory.Equivalence.mk (tensorRight W) (tensorRight h.inverse)
    ((rightUnitorNatIso C).symm ≪≫ (tensoringRight C).mapIso h.tensorInverseIso.symm ≪≫
      tensorRightTensor W h.inverse)
    ((tensorRightTensor h.inverse W).symm ≪≫ (tensoringRight C).mapIso h.inverseTensorIso ≪≫
      rightUnitorNatIso C)

/-- The unit object with its tensor inverse. -/
def unit : TensorInverse (𝟙_ C) :=
  ⟨𝟙_ C, λ_ (𝟙_ C), λ_ (𝟙_ C)⟩

/-- Tensor products have the inverses in reverse order. -/
def tensor (k : TensorInverse Z) : TensorInverse (W ⊗ Z) where
  inverse := k.inverse ⊗ h.inverse
  tensorInverseIso :=
    (α_ W Z (k.inverse ⊗ h.inverse)) ≪≫
      (Iso.refl W ⊗ᵢ (α_ Z k.inverse h.inverse).symm) ≪≫
      (Iso.refl W ⊗ᵢ (k.tensorInverseIso ⊗ᵢ Iso.refl h.inverse)) ≪≫
      (Iso.refl W ⊗ᵢ (λ_ h.inverse)) ≪≫ h.tensorInverseIso
  inverseTensorIso :=
    (α_ k.inverse h.inverse (W ⊗ Z)) ≪≫
      (Iso.refl k.inverse ⊗ᵢ (α_ h.inverse W Z).symm) ≪≫
      (Iso.refl k.inverse ⊗ᵢ (h.inverseTensorIso ⊗ᵢ Iso.refl Z)) ≪≫
      (Iso.refl k.inverse ⊗ᵢ (λ_ Z)) ≪≫ k.inverseTensorIso

end TensorInverse

variable {W Z : C}

/-- Left multiplication by an invertible object is bijective on unit endomorphisms. -/
theorem leftUnitEnd_bijective (h : TensorInverse W) : Function.Bijective (leftUnitEnd W) :=
  ((λ_ W).homCongr (λ_ W)).bijective.comp
    (h.tensorRightEquivalence.fullyFaithfulFunctor.map_bijective (𝟙_ C) (𝟙_ C))

/-- For a tensor-invertible object, the right action of unit endomorphisms is bijective. -/
theorem rightUnitEnd_bijective (h : TensorInverse W) : Function.Bijective (rightUnitEnd W) :=
  ((ρ_ W).homCongr (ρ_ W)).bijective.comp
    (h.tensorLeftEquivalence.fullyFaithfulFunctor.map_bijective (𝟙_ C) (𝟙_ C))

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The unit endomorphism algebra is commutative by naturality of
the right unit action at the unit. -/
theorem unitEnd_mul_comm (a b : End (𝟙_ C)) : a * b = b * a :=
  End.ext (by
    simpa only [End.mul_asHom, rightUnitEnd_unit] using rightUnitEnd_natural a.asHom b.asHom)

def whiskerEndAlgHom (F : C ⥤ C) [F.Additive] [F.Linear ℂ]
    {A B : C} (i : F.obj A ≅ B) : End A →ₐ[ℂ] End B where
  toFun z := i.conj (F.mapEnd A z)
  map_one' := (i.conj.toMonoidHom.comp (F.mapEnd A)).map_one
  map_mul' := (i.conj.toMonoidHom.comp (F.mapEnd A)).map_mul
  map_zero' := by
    apply End.ext
    simp
  map_add' a b := by
    apply End.ext
    simp [Preadditive.comp_add, Preadditive.add_comp]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    apply End.ext
    simp [Linear.comp_smul, Linear.smul_comp]

/-- Whiskering a unit endomorphism on the left, as an algebra map. -/
def leftUnitEndAlgHom (W : C) : End (𝟙_ C) →ₐ[ℂ] End W :=
  whiskerEndAlgHom (tensorRight W) (λ_ W)

/-- Whiskering a unit endomorphism on the right, as an algebra map. -/
def rightUnitEndAlgHom (W : C) : End (𝟙_ C) →ₐ[ℂ] End W :=
  whiskerEndAlgHom (tensorLeft W) (ρ_ W)

/-- The left unit endomorphism algebra map sends `u` to the left unit endomorphism of `W` by `u`. -/
@[simp]
theorem leftUnitEndAlgHom_asHom (W : C) (u : End (𝟙_ C)) :
    (leftUnitEndAlgHom W u).asHom = leftUnitEnd W u.asHom := rfl

/-- The right unit endomorphism algebra map sends `u` to the right unit endomorphism of `W` by `u`. -/
@[simp]
theorem rightUnitEndAlgHom_asHom (W : C) (u : End (𝟙_ C)) :
    (rightUnitEndAlgHom W u).asHom = rightUnitEnd W u.asHom := rfl

/-- Scalars act on a tensor-invertible object by left whiskering, giving an algebra isomorphism
    `End 𝟙 ≃ End W`. -/
def leftUnitEndAlgEquiv (h : TensorInverse W) : End (𝟙_ C) ≃ₐ[ℂ] End W :=
  AlgEquiv.ofBijective (leftUnitEndAlgHom W)
    (End.homEquiv.symm.bijective.comp ((leftUnitEnd_bijective h).comp End.homEquiv.bijective))

/-- Scalars act on a tensor-invertible object by right whiskering, giving an algebra isomorphism
    `End 𝟙 ≃ End W`. -/
def rightUnitEndAlgEquiv (h : TensorInverse W) : End (𝟙_ C) ≃ₐ[ℂ] End W :=
  AlgEquiv.ofBijective (rightUnitEndAlgHom W)
    (End.homEquiv.symm.bijective.comp ((rightUnitEnd_bijective h).comp End.homEquiv.bijective))

/-- The automorphism moving a unit endomorphism from the left of an
invertible object to the right. -/
def unitTransport (h : TensorInverse W) : End (𝟙_ C) ≃ₐ[ℂ] End (𝟙_ C) :=
  (leftUnitEndAlgEquiv h).trans (rightUnitEndAlgEquiv h).symm

/-- The same unit transport on the underlying Hom space. -/
def unitTransportLinear (h : TensorInverse W) : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[ℂ] (𝟙_ C ⟶ 𝟙_ C) :=
  End.linearEquiv.symm.trans ((unitTransport h).toLinearEquiv.trans End.linearEquiv)

/-- The right action of the transported unit endomorphism equals the left action of the original
    one. -/
theorem rightUnitEnd_unitTransport (h : TensorInverse W) (u : 𝟙_ C ⟶ 𝟙_ C) :
    rightUnitEnd W (unitTransportLinear h u) = leftUnitEnd W u :=
  congrArg End.asHom ((rightUnitEndAlgEquiv h).apply_symm_apply (leftUnitEndAlgEquiv h (End.of u)))

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The left action of a unit endomorphism is natural. -/
theorem leftUnitEnd_natural (f : W ⟶ Z) (u : 𝟙_ C ⟶ 𝟙_ C) :
    leftUnitEnd W u ≫ f = f ≫ leftUnitEnd Z u := by
  simp only [leftUnitEnd, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- On the unit object, the left action of a unit endomorphism is the endomorphism itself. -/
@[simp]
theorem leftUnitEnd_unit (u : 𝟙_ C ⟶ 𝟙_ C) : leftUnitEnd (𝟙_ C) u = u := by
  have compare : (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 _ := by
    rw [← unitors_equal, Iso.inv_hom_id]
  rw [leftUnitEnd, unitors_equal, rightUnitor_naturality, ← Category.assoc, compare, Category.id_comp]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Right whiskering the left unit action on `W` by `Z` is the left unit action on `W ⊗ Z`. -/
theorem rightWhisker_leftUnitEnd (W Z : C) (u : 𝟙_ C ⟶ 𝟙_ C) :
    leftUnitEnd W u ▷ Z = leftUnitEnd (W ⊗ Z) u := by
  simp only [leftUnitEnd, comp_whiskerRight, leftUnitor_tensor_inv, leftUnitor_tensor_hom, Category.assoc]
  rw [← associator_naturality_left_assoc, Iso.hom_inv_id_assoc]

/-- The unit transport does not depend on the chosen tensor inverse of isomorphic objects. -/
theorem unitTransportLinear_iso (h : TensorInverse W) (k : TensorInverse Z) (i : W ≅ Z)
    (u : 𝟙_ C ⟶ 𝟙_ C) :
    unitTransportLinear h u = unitTransportLinear k u := by
  apply (rightUnitEnd_bijective k).injective
  apply (cancel_epi i.hom).mp
  rw [← rightUnitEnd_natural, rightUnitEnd_unitTransport, leftUnitEnd_natural, rightUnitEnd_unitTransport]

/-- The unit transport does not depend on the isomorphism. -/
theorem unitTransport_iso (h : TensorInverse W) (k : TensorInverse Z) (i : W ≅ Z) :
    unitTransport h = unitTransport k := by
  ext u
  exact unitTransportLinear_iso h k i u.asHom

/-- Unit transport along the unit is the identity. -/
@[simp]
theorem unitTransport_unit : unitTransport (TensorInverse.unit (C := C)) = AlgEquiv.refl := by
  ext u
  change unitTransportLinear (TensorInverse.unit (C := C)) u.asHom = u.asHom
  rw [← rightUnitEnd_unit (unitTransportLinear (TensorInverse.unit (C := C)) u.asHom),
    rightUnitEnd_unitTransport, leftUnitEnd_unit]

/-- Moving the scalar past the first tensor factor and then past the
second gives the unit transport for their tensor product. -/
theorem unitTransportLinear_tensor (h : TensorInverse W) (k : TensorInverse Z)
    (u : 𝟙_ C ⟶ 𝟙_ C) :
    unitTransportLinear (h.tensor k) u = unitTransportLinear k (unitTransportLinear h u) := by
  apply (rightUnitEnd_bijective (h.tensor k)).injective
  rw [rightUnitEnd_unitTransport, ← rightWhisker_leftUnitEnd, ← rightUnitEnd_unitTransport h,
    rightUnitEnd_rightWhisker, ← rightUnitEnd_unitTransport k, leftWhisker_rightUnitEnd]

/-- The unit transport of a tensor isomorphism is the composite of the transports. -/
theorem unitTransport_tensor (h : TensorInverse W) (k : TensorInverse Z) :
    unitTransport (h.tensor k) = (unitTransport h).trans (unitTransport k) := by
  ext u
  exact unitTransportLinear_tensor h k u.asHom


section Dagger

variable (D : MonoidalDagger C)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Left unit endomorphisms commute with the adjoint. -/
theorem leftUnitEnd_adjoint (u : 𝟙_ C ⟶ 𝟙_ C) :
    D.adjoint (leftUnitEnd W u) = leftUnitEnd W (D.adjoint u) := by
  have inv : D.adjoint (λ_ W).inv = (λ_ W).hom := by
    rw [← D.adjoint_leftUnitor, D.adjoint_adjoint]
  simp only [leftUnitEnd, D.adjoint_comp, D.adjoint_leftUnitor, inv, D.adjoint_whiskerRight, Category.assoc]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The adjoint of the right unit action of `u` is the right unit action of the adjoint of `u`. -/
theorem rightUnitEnd_adjoint (u : 𝟙_ C ⟶ 𝟙_ C) :
    D.adjoint (rightUnitEnd W u) = rightUnitEnd W (D.adjoint u) := by
  have inv : D.adjoint (ρ_ W).inv = (ρ_ W).hom := by
    rw [← D.adjoint_rightUnitor, D.adjoint_adjoint]
  simp only [rightUnitEnd, D.adjoint_comp, D.adjoint_rightUnitor, inv, D.adjoint_whiskerLeft, Category.assoc]

/-- Transport preserves the adjoint on the unit algebra. -/
theorem unitTransportLinear_adjoint (h : TensorInverse W) (u : 𝟙_ C ⟶ 𝟙_ C) :
    unitTransportLinear h (D.adjoint u) = D.adjoint (unitTransportLinear h u) := by
  apply (rightUnitEnd_bijective h).injective
  rw [rightUnitEnd_unitTransport, ← leftUnitEnd_adjoint D, ← rightUnitEnd_unitTransport h u,
    rightUnitEnd_adjoint D]

/-- The unit automorphism as a star algebra equivalence for the
star supplied by the monoidal dagger. -/
def unitTransportStar [Star (End (𝟙_ C))]
    (starHom : ∀ u : End (𝟙_ C), (star u).asHom = D.adjoint u.asHom)
    (h : TensorInverse W) : End (𝟙_ C) ≃⋆ₐ[ℂ] End (𝟙_ C) :=
  StarAlgEquiv.ofAlgEquiv (unitTransport h) (by
    intro u
    apply End.ext
    change unitTransportLinear h (star u).asHom = (star (unitTransport h u)).asHom
    rw [starHom, starHom]
    exact unitTransportLinear_adjoint D h u.asHom)


variable [Star (End (𝟙_ C))] (starHom : ∀ u : End (𝟙_ C), (star u).asHom = D.adjoint u.asHom)

/-- Unit transport is invariant under isomorphism. -/
theorem unitTransportStar_iso (h : TensorInverse W) (k : TensorInverse Z) (i : W ≅ Z) :
    unitTransportStar D starHom h = unitTransportStar D starHom k :=
  StarAlgEquiv.toAlgEquiv_injective (unitTransport_iso h k i)

/-- Unit transport along the unit is the identity star-algebra equivalence. -/
@[simp]
theorem unitTransportStar_unit :
    unitTransportStar D starHom (TensorInverse.unit (C := C)) = StarAlgEquiv.refl ℂ _ :=
  StarAlgEquiv.toAlgEquiv_injective unitTransport_unit

/-- Unit transport along a tensor product. -/
theorem unitTransportStar_tensor (h : TensorInverse W) (k : TensorInverse Z) :
    unitTransportStar D starHom (h.tensor k) =
      (unitTransportStar D starHom h).trans (unitTransportStar D starHom k) :=
  StarAlgEquiv.toAlgEquiv_injective (unitTransport_tensor h k)

end Dagger

end SymPlGH.CompactOpening
