module

public import SymPlGH.Evaluation.Odd.Chains.BimPullbackUnit
public import SymPlGH.Evaluation.Odd.Chains.BimPositions
public import SymPlGH.Evaluation.Odd.Chains.BimHostIso

@[expose] public section

attribute [local simp] Function.swap

/-!
# A Frobenius algebra pulled back along a surjective star homomorphism (Lemma 15.17 and Section 44)

See Lemma 15.17 and Section 44.

Let `π : K → K'` be a surjective unital star homomorphism of references with central support `p` (`PullSupport`).
The bimodules over `K'` pulled back to `K` are supported on `p`: `p` acts as the identity on both sides
(`unitLeft_support_pullObj`, `unitRight_support_pullObj`), and the range projection of the unit comparison is the
action of `p` (`adj_pullUnit_comp_pullUnit`). So a special Frobenius algebra `A` over `K'` pulls back to a special
Frobenius algebra over `K` (`FrobeniusAlgebra.pull`): on the pulled object, with the product through the tensorator
and the unit through the adjoint of the unit comparison. The unit laws come from the pulled unitors
(`pull_leftUnitor`, `pull_rightUnitor`) and the support; associativity, specialness and the Frobenius law from the
naturality, associativity and unitarity of the tensorators.

Conversely, maps over `K` between pulled bimodules are maps over `K'` (`pullHomInv`), so a special Frobenius structure
`(m, u)` on a pulled object `pullObj X` is one on `X` over `K'` (`FrobeniusAlgebra.unpull`), with the product
`pullHomInv ((T_(X,X))⁻¹ m)` and the unit `pullHomInv (π_unit u)`; it pulls back to `(m, u)` (`pull_unpull_mul`,
`pull_unpull_unit`), the unit laws using the inverse pulled unitors (`pull_leftUnitor_inv`, `pull_rightUnitor_inv`)
and the support of `u` (`adj_pullUnit_comp_pullUnit_comp`). The rows of an endomorphism `f` of `X` against the
unpulled product are those of its pullback against `m` (`unpull_exposed`, `unpull_exposedRight`, `unpull_vacuum`,
`unpull_unit_comp`), and adjoints, idempotence and nonvanishing are read off the pullback.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory MulOpposite SymPlGH.Evaluation.Odd.Structure

variable {K K' : Type} [Ring K] [Algebra ℂ K] [StarRing K] [Ring K'] [Algebra ℂ K'] [StarRing K']
  {F : RefFrobenius K} {F' : RefFrobenius K'} {π : K →⋆ₐ[ℂ] K'}

/-- **A pulled bimodule is supported on the central support on the left.** -/
theorem unitLeft_support_pullObj (P : PullSupport F F' π) (M : BimCat F') :
    unitLeft (centralUnit (F := F) P.p P.central) (pullObj π M) = 𝟙 _ := by
  apply mat_injective
  rw [mat_unitLeft, mat_id]
  change M.bim.left (π P.p) = 1
  rw [P.map_p, map_one]

/-- **A pulled bimodule is supported on the central support on the right.** -/
theorem unitRight_support_pullObj (P : PullSupport F F' π) (M : BimCat F') :
    unitRight (centralUnit (F := F) P.p P.central) (pullObj π M) = 𝟙 _ := by
  apply mat_injective
  rw [mat_unitRight, mat_id]
  change M.bim.right (op (π P.p)) = 1
  rw [P.map_p, op_one, map_one]

/-- **The range projection of the unit comparison is the central support.** -/
theorem adj_pullUnit_comp_pullUnit (P : PullSupport F F' π) :
    adj (pullUnit (F := F) (F' := F') (π := π)) ≫ pullUnit = centralUnit (F := F) P.p P.central :=
  mat_injective (by rw [mat_pullUnit_range P, mat_centralUnit])

variable (hπ : Function.Surjective π)

/-- The tensorator carries a pulled map on the left factor to the pulled whiskering. -/
theorem whiskerRight_pullTensor {A B : BimCat F'} (f : A ⟶ B) (C : BimCat F') :
    (pullHom (F := F) (π := π) f ▷ pullObj π C) ≫ (pullTensor hπ B C).hom =
      (pullTensor hπ A C).hom ≫ pullHom (f ▷ C) := by
  have h := pullTensor_natural (F := F) hπ f (𝟙 C)
  rw [pullHom_id] at h
  show _ = (pullTensor hπ A C).hom ≫ pullHom (F := F) (π := π) (tensorHom f (𝟙 C))
  rw [h, Iso.hom_inv_id_assoc, MonoidalCategory.tensorHom_id]

/-- The tensorator carries a pulled map on the right factor to the pulled whiskering. -/
theorem whiskerLeft_pullTensor (A : BimCat F') {B C : BimCat F'} (g : B ⟶ C) :
    (pullObj (F := F) π A ◁ pullHom g) ≫ (pullTensor hπ A C).hom =
      (pullTensor hπ A B).hom ≫ pullHom (A ◁ g) := by
  have h := pullTensor_natural (F := F) hπ (𝟙 A) g
  rw [pullHom_id] at h
  show _ = (pullTensor hπ A B).hom ≫ pullHom (F := F) (π := π) (tensorHom (𝟙 A) g)
  rw [h, Iso.hom_inv_id_assoc, MonoidalCategory.id_tensorHom]

/-- **The pulled associator**, with the tensor products written as such. -/
theorem pullHom_associator_hom (A B C : BimCat F') :
    pullHom (F := F) (π := π) (α_ A B C).hom =
      (pullTensor hπ (A ⊗ B) C).inv ≫ ((pullTensor hπ A B).inv ▷ pullObj π C) ≫
        (α_ (pullObj π A) (pullObj π B) (pullObj π C)).hom ≫ (pullObj π A ◁ (pullTensor hπ B C).hom) ≫
        (pullTensor hπ A (B ⊗ C)).hom :=
  pullTensor_assoc (F := F) hπ A B C

/-- **The pulled inverse associator.** -/
theorem pullHom_associator_inv (A B C : BimCat F') :
    pullHom (F := F) (π := π) (α_ A B C).inv =
      (pullTensor hπ A (B ⊗ C)).inv ≫ (pullObj π A ◁ (pullTensor hπ B C).inv) ≫
        (α_ (pullObj π A) (pullObj π B) (pullObj π C)).inv ≫ ((pullTensor hπ A B).hom ▷ pullObj π C) ≫
        (pullTensor hπ (A ⊗ B) C).hom := by
  have hinv : pullHom (F := F) (π := π) (α_ A B C).hom ≫ pullHom (α_ A B C).inv = 𝟙 _ := by
    rw [← pullHom_comp, Iso.hom_inv_id, pullHom_id]
  rw [pullHom_associator_hom hπ] at hinv
  have hYX : ((pullTensor hπ A (B ⊗ C)).inv ≫ (pullObj (F := F) π A ◁ (pullTensor hπ B C).inv) ≫
      (α_ (pullObj π A) (pullObj π B) (pullObj π C)).inv ≫ ((pullTensor hπ A B).hom ▷ pullObj π C) ≫
      (pullTensor hπ (A ⊗ B) C).hom) ≫
      ((pullTensor hπ (A ⊗ B) C).inv ≫ ((pullTensor hπ A B).inv ▷ pullObj π C) ≫
        (α_ (pullObj π A) (pullObj π B) (pullObj π C)).hom ≫ (pullObj π A ◁ (pullTensor hπ B C).hom) ≫
        (pullTensor hπ A (B ⊗ C)).hom) = 𝟙 _ := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  calc pullHom (F := F) (π := π) (α_ A B C).inv
      = (((pullTensor hπ A (B ⊗ C)).inv ≫ (pullObj (F := F) π A ◁ (pullTensor hπ B C).inv) ≫
          (α_ (pullObj π A) (pullObj π B) (pullObj π C)).inv ≫ ((pullTensor hπ A B).hom ▷ pullObj π C) ≫
          (pullTensor hπ (A ⊗ B) C).hom) ≫
        ((pullTensor hπ (A ⊗ B) C).inv ≫ ((pullTensor hπ A B).inv ▷ pullObj π C) ≫
          (α_ (pullObj π A) (pullObj π B) (pullObj π C)).hom ≫ (pullObj π A ◁ (pullTensor hπ B C).hom) ≫
          (pullTensor hπ A (B ⊗ C)).hom)) ≫ pullHom (α_ A B C).inv := by rw [hYX, Category.id_comp]
    _ = _ := by rw [Category.assoc, hinv]; exact Category.comp_id _

variable (P : PullSupport F F' π)

/-- **The pullback of a special Frobenius algebra** along a surjective star homomorphism with central support: the
pulled object, with the product through the tensorator and the unit through the adjoint of the unit comparison. -/
def FrobeniusAlgebra.pull (A : FrobeniusAlgebra (bimMonoidalDagger (F := F'))) :
    FrobeniusAlgebra (bimMonoidalDagger (F := F)) where
  obj := pullObj π A.obj
  mul := (pullTensor hπ A.obj A.obj).hom ≫ pullHom A.mul
  unit := adj (pullUnit (F := F) (F' := F') (π := π)) ≫ pullHom A.unit
  mul_assoc := by
    have hR := whiskerRight_pullTensor (F := F) hπ A.mul A.obj
    have hL := whiskerLeft_pullTensor (F := F) hπ A.obj A.mul
    have hm : pullHom (F := F) (π := π) ((A.mul ▷ A.obj) ≫ A.mul) =
        pullHom (F := F) (π := π) ((α_ A.obj A.obj A.obj).hom ≫ (A.obj ◁ A.mul) ≫ A.mul) := by rw [A.mul_assoc]
    rw [pullHom_comp, pullHom_comp, pullHom_comp, pullHom_associator_hom hπ] at hm
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, reassoc_of% hR, hm]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp, ← reassoc_of% hL, MonoidalCategory.whiskerLeft_comp_assoc]
  unit_mul := by
    have h1 := whiskerRight_pullTensor (F := F) hπ A.unit A.obj
    have h2 : (A.unit ▷ A.obj) ≫ A.mul = (λ_ A.obj).hom := by
      calc (A.unit ▷ A.obj) ≫ A.mul = (λ_ A.obj).hom ≫ (λ_ A.obj).inv ≫ (A.unit ▷ A.obj) ≫ A.mul := by
            rw [Iso.hom_inv_id_assoc]
        _ = (λ_ A.obj).hom := by rw [A.unit_mul, Category.comp_id]
    have h3 := pull_leftUnitor hπ P A.obj
    have h4 : pullHom (F := F) (π := π) (A.unit ▷ A.obj) ≫ pullHom A.mul = pullHom (λ_ A.obj).hom := by
      rw [← pullHom_comp, h2]
    rw [h3] at h4
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, reassoc_of% h1, h4,
      Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, adj_pullUnit_comp_pullUnit P]
    exact unitLeft_support_pullObj P A.obj
  mul_unit := by
    have h1 := whiskerLeft_pullTensor (F := F) hπ A.obj A.unit
    have h2 : (A.obj ◁ A.unit) ≫ A.mul = (ρ_ A.obj).hom := by
      calc (A.obj ◁ A.unit) ≫ A.mul = (ρ_ A.obj).hom ≫ (ρ_ A.obj).inv ≫ (A.obj ◁ A.unit) ≫ A.mul := by
            rw [Iso.hom_inv_id_assoc]
        _ = (ρ_ A.obj).hom := by rw [A.mul_unit, Category.comp_id]
    have h3 := pull_rightUnitor hπ P A.obj
    have h4 : pullHom (F := F) (π := π) (A.obj ◁ A.unit) ≫ pullHom A.mul = pullHom (ρ_ A.obj).hom := by
      rw [← pullHom_comp, h2]
    rw [h3] at h4
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h1, h4,
      Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, adj_pullUnit_comp_pullUnit P]
    exact unitRight_support_pullObj P A.obj
  special := by
    change adj ((pullTensor hπ A.obj A.obj).hom ≫ pullHom A.mul) ≫ (pullTensor hπ A.obj A.obj).hom ≫
      pullHom A.mul = 𝟙 _
    have hs : pullHom (F := F) (π := π) (adj A.mul ≫ A.mul) = 𝟙 _ := by
      rw [show adj A.mul ≫ A.mul = 𝟙 _ from A.special, pullHom_id]
    rw [adj_comp_bim', ← pullHom_adj, pullTensor_unitary, Category.assoc, Iso.inv_hom_id_assoc, ← pullHom_comp, hs]
  frobenius := by
    change (pullObj (F := F) π A.obj ◁ adj ((pullTensor hπ A.obj A.obj).hom ≫ pullHom A.mul)) ≫
        (α_ (pullObj π A.obj) (pullObj π A.obj) (pullObj π A.obj)).inv ≫
        (((pullTensor hπ A.obj A.obj).hom ≫ pullHom A.mul) ▷ pullObj π A.obj) =
      ((pullTensor hπ A.obj A.obj).hom ≫ pullHom A.mul) ≫ adj ((pullTensor hπ A.obj A.obj).hom ≫ pullHom A.mul)
    have hf : pullHom (F := F) (π := π) (A.mul ≫ adj A.mul) =
        pullHom (F := F) (π := π) ((A.obj ◁ adj A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ (A.mul ▷ A.obj)) := by
      rw [show (A.obj ◁ adj A.mul) ≫ (α_ A.obj A.obj A.obj).inv ≫ (A.mul ▷ A.obj) = A.mul ≫ adj A.mul from
        A.frobenius]
    have hL := whiskerLeft_pullTensor (F := F) hπ A.obj (adj A.mul)
    have hR := whiskerRight_pullTensor (F := F) hπ A.mul A.obj
    have eL : pullHom (F := F) (π := π) (A.obj ◁ adj A.mul) =
        (pullTensor hπ A.obj A.obj).inv ≫ (pullObj π A.obj ◁ pullHom (adj A.mul)) ≫
          (pullTensor hπ A.obj (A.obj ⊗ A.obj)).hom := by
      rw [hL, Iso.inv_hom_id_assoc]
    have eR : pullHom (F := F) (π := π) (A.mul ▷ A.obj) =
        (pullTensor hπ (A.obj ⊗ A.obj) A.obj).inv ≫ (pullHom A.mul ▷ pullObj π A.obj) ≫
          (pullTensor hπ A.obj A.obj).hom := by
      rw [hR, Iso.inv_hom_id_assoc]
    rw [pullHom_comp, pullHom_comp, pullHom_comp, eL, eR, pullHom_associator_inv hπ] at hf
    rw [adj_comp_bim', ← pullHom_adj, pullTensor_unitary, Category.assoc, reassoc_of% hf]
    simp only [Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
    simp only [Category.assoc]


/-- The pullback of a left whiskering through the tensorators. -/
theorem pullHom_whiskerLeft_eq (A : BimCat F') {B C : BimCat F'} (g : B ⟶ C) :
    pullHom (F := F) (π := π) (A ◁ g) =
      (pullTensor hπ A B).inv ≫ (pullObj π A ◁ pullHom g) ≫ (pullTensor hπ A C).hom := by
  rw [whiskerLeft_pullTensor hπ A g, Iso.inv_hom_id_assoc]

/-- The pullback of a right whiskering through the tensorators. -/
theorem pullHom_whiskerRight_eq {A B : BimCat F'} (f : A ⟶ B) (C : BimCat F') :
    pullHom (F := F) (π := π) (f ▷ C) =
      (pullTensor hπ A C).inv ≫ (pullHom f ▷ pullObj π C) ≫ (pullTensor hπ B C).hom := by
  rw [whiskerRight_pullTensor hπ f C, Iso.inv_hom_id_assoc]

/-- The inverse tensorator is the adjoint of the tensorator. -/
theorem pullTensor_unitary_inv (M N : BimCat F') :
    adj (pullTensor (F := F) hπ M N).inv = (pullTensor hπ M N).hom := by
  rw [← pullTensor_unitary, adj_adj_host]

include P in
/-- **The pulled inverse left unitor**, the adjoint of `pull_leftUnitor`. -/
theorem pull_leftUnitor_inv (M : BimCat F') :
    pullHom (F := F) (π := π) (λ_ M).inv =
      (λ_ (pullObj (F := F) π M)).inv ≫ (adj (pullUnit (F := F) (F' := F') (π := π)) ▷ pullObj π M) ≫
        (pullTensor hπ (𝟙_ (BimCat F')) M).hom := by
  have h := congrArg adj (pull_leftUnitor hπ P M)
  rw [← pullHom_adj, adj_comp_bim', adj_comp_bim', pullTensor_unitary_inv hπ] at h
  have e1 : adj (λ_ M).hom = (λ_ M).inv := (bimMonoidalDagger (F := F')).adjoint_leftUnitor M
  have e2 : adj (λ_ (pullObj (F := F) π M)).hom = (λ_ (pullObj π M)).inv :=
    (bimMonoidalDagger (F := F)).adjoint_leftUnitor _
  have e3 : adj (pullUnit (F := F) (F' := F') (π := π) ▷ pullObj π M) =
      adj (pullUnit (F := F) (F' := F') (π := π)) ▷ pullObj π M :=
    (bimMonoidalDagger (F := F)).adjoint_whiskerRight _ _
  rw [e1, e2, e3, Category.assoc] at h
  exact h

include P in
/-- **The pulled inverse right unitor**, the adjoint of `pull_rightUnitor`. -/
theorem pull_rightUnitor_inv (M : BimCat F') :
    pullHom (F := F) (π := π) (ρ_ M).inv =
      (ρ_ (pullObj (F := F) π M)).inv ≫ (pullObj π M ◁ adj (pullUnit (F := F) (F' := F') (π := π))) ≫
        (pullTensor hπ M (𝟙_ (BimCat F'))).hom := by
  have h := congrArg adj (pull_rightUnitor hπ P M)
  rw [← pullHom_adj, adj_comp_bim', adj_comp_bim', pullTensor_unitary_inv hπ] at h
  have e1 : adj (ρ_ M).hom = (ρ_ M).inv := (bimMonoidalDagger (F := F')).adjoint_rightUnitor M
  have e2 : adj (ρ_ (pullObj (F := F) π M)).hom = (ρ_ (pullObj π M)).inv :=
    (bimMonoidalDagger (F := F)).adjoint_rightUnitor _
  have e3 : adj (pullObj π M ◁ pullUnit (F := F) (F' := F') (π := π)) =
      pullObj π M ◁ adj (pullUnit (F := F) (F' := F') (π := π)) :=
    (bimMonoidalDagger (F := F)).adjoint_whiskerLeft _ _
  rw [e1, e2, e3, Category.assoc] at h
  exact h

include P in
/-- A map out of the unit into a pulled object is supported on the central support: the range projection of the unit
comparison fixes it. -/
theorem adj_pullUnit_comp_pullUnit_comp {X : BimCat F'} (u : 𝟙_ (BimCat F) ⟶ pullObj (F := F) π X) :
    adj (pullUnit (F := F) (F' := F') (π := π)) ≫ pullUnit ≫ u = u := by
  rw [← Category.assoc, adj_pullUnit_comp_pullUnit P]
  have hz : unitLeft (centralUnit (F := F) P.p P.central) (𝟙_ (BimCat F)) = centralUnit (F := F) P.p P.central := by
    unfold unitLeft
    rw [unitors_inv_equal, unitors_equal, MonoidalCategory.rightUnitor_naturality, Iso.inv_hom_id_assoc]
  calc centralUnit (F := F) P.p P.central ≫ u =
        unitLeft (centralUnit (F := F) P.p P.central) (𝟙_ (BimCat F)) ≫ u := by rw [hz]
    _ = u ≫ unitLeft (centralUnit (F := F) P.p P.central) (pullObj π X) := unitLeft_natural _ u
    _ = u := by rw [unitLeft_support_pullObj P X, Category.comp_id]

section Unpull

variable (X : BimCat F') (m : pullObj (F := F) π X ⊗ pullObj π X ⟶ pullObj π X)
  (u : 𝟙_ (BimCat F) ⟶ pullObj (F := F) π X)
  (hassoc : (m ▷ pullObj π X) ≫ m = (α_ (pullObj π X) (pullObj π X) (pullObj π X)).hom ≫ (pullObj π X ◁ m) ≫ m)
  (hunitL : (λ_ (pullObj (F := F) π X)).inv ≫ (u ▷ pullObj π X) ≫ m = 𝟙 _)
  (hunitR : (ρ_ (pullObj (F := F) π X)).inv ≫ (pullObj π X ◁ u) ≫ m = 𝟙 _)
  (hspecial : adj m ≫ m = 𝟙 _)
  (hfrob : (pullObj π X ◁ adj m) ≫ (α_ (pullObj π X) (pullObj π X) (pullObj π X)).inv ≫ (m ▷ pullObj π X) =
    m ≫ adj m)

include P hassoc hunitL hunitR hspecial hfrob in
/-- **A Frobenius structure on a pulled object, read over the corner** (Lemma 15.17 and Section 44): a special
Frobenius structure `(m, u)` on `pullObj X` over `K` gives one on `X` over `K'`, whose product and unit are pulled to
`m` and `u` through the tensorator and the unit comparison (`pull_unpull_mul`, `pull_unpull_unit`). -/
def FrobeniusAlgebra.unpull : FrobeniusAlgebra (bimMonoidalDagger (F := F')) where
  obj := X
  mul := pullHomInv (M := X ⊗ X) hπ ((pullTensor hπ X X).inv ≫ m)
  unit := pullHomInv (M := 𝟙_ (BimCat F')) hπ (pullUnit (F := F) (F' := F') (π := π) ≫ u)
  mul_assoc := by
    apply pullHom_injective (F := F) (π := π)
    rw [pullHom_comp, pullHom_comp, pullHom_comp, pullHom_whiskerRight_eq hπ, pullHom_whiskerLeft_eq hπ,
      pullHom_associator_hom hπ, pullHom_pullHomInv]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_hom_inv_assoc]
    rw [hassoc]
  unit_mul := by
    apply pullHom_injective (F := F) (π := π)
    have hw : (adj (pullUnit (F := F) (F' := F') (π := π)) ▷ pullObj π X) ≫ (pullUnit ▷ pullObj π X) ≫
        (u ▷ pullObj π X) = u ▷ pullObj π X := by
      rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight,
        adj_pullUnit_comp_pullUnit_comp P u]
    rw [pullHom_comp, pullHom_comp, pull_leftUnitor_inv hπ P, pullHom_whiskerRight_eq hπ, pullHom_pullHomInv,
      pullHom_pullHomInv, pullHom_id]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.comp_whiskerRight]
    rw [reassoc_of% hw]
    exact hunitL
  mul_unit := by
    apply pullHom_injective (F := F) (π := π)
    have hw : (pullObj π X ◁ adj (pullUnit (F := F) (F' := F') (π := π))) ≫ (pullObj π X ◁ pullUnit) ≫
        (pullObj π X ◁ u) = pullObj π X ◁ u := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
        adj_pullUnit_comp_pullUnit_comp P u]
    rw [pullHom_comp, pullHom_comp, pull_rightUnitor_inv hπ P, pullHom_whiskerLeft_eq hπ, pullHom_pullHomInv,
      pullHom_pullHomInv, pullHom_id]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% hw]
    exact hunitR
  special := by
    apply pullHom_injective (F := F) (π := π)
    change adj ((pullTensor hπ X X).inv ≫ m) ≫ (pullTensor hπ X X).inv ≫ m = 𝟙 _
    rw [adj_comp_bim', pullTensor_unitary_inv hπ, Category.assoc, Iso.hom_inv_id_assoc]
    exact hspecial
  frobenius := by
    apply pullHom_injective (F := F) (π := π)
    change pullHom (F := F) (π := π) (X ◁ adj (pullHomInv (M := X ⊗ X) hπ ((pullTensor hπ X X).inv ≫ m))) ≫
        pullHom (F := F) (π := π) (α_ X X X).inv ≫
        pullHom (F := F) (π := π) (pullHomInv (M := X ⊗ X) hπ ((pullTensor hπ X X).inv ≫ m) ▷ X) =
      ((pullTensor hπ X X).inv ≫ m) ≫ adj ((pullTensor hπ X X).inv ≫ m)
    rw [pullHom_whiskerLeft_eq hπ, pullHom_whiskerRight_eq hπ, pullHom_associator_inv hπ, pullHom_adj,
      pullHom_pullHomInv, adj_comp_bim', pullTensor_unitary_inv hπ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_hom_inv_assoc,
      MonoidalCategory.hom_inv_whiskerRight_assoc]
    rw [reassoc_of% hfrob]

end Unpull

end SymPlGH.Evaluation.Odd.Chains.BimCat
