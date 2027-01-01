module

public import SymPlGH.Decision.Spaces.Graded.GInputs
public import SymPlGH.Decision.Spaces.Pair.BimFunctorComp
public import SymPlGH.Decision.Spaces.Pair.EnvelopeRealization
public import SymPlGH.Evaluation.Odd.Chains.BimImagePositions

@[expose] public section

attribute [local simp] Function.swap

/-!
# Bridges realized in bimodules

Section 44. Bridges of a category
realized by a unitary monoidal functor into bimodules over the reference are bridges of the bimodules
(`Bridges.realize`): the realized isometries `ε ≫ G(a_i) ≫ μ⁻¹` have the realized projections `ε ≫ G(e_i) ≫ ε⁻¹`
(`realA_proj`), orthogonal and summing to the image of the part (`UnitBridges.realize`: bridges of a part `c` of the
unit, at a realization sending `c` to the identity of the reference), and the realized bridges keep their supports.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-! ### Adjoints in the bimodules -/

/-- The dagger of the bimodule category is the matrix adjoint. -/
theorem bim_adjoint_eq {M N : BimCat F} (f : M ⟶ N) : (bimMonoidalDagger (F := F)).adjoint f = adj f := rfl

/-! ### Bridges of a part of the unit -/

section Unit

variable (d) in
/-- **Bridges of a part `c` of the unit** (Section 44 at a projection of the unit): the indices of a partition of `c`,
the chosen index of the component of each index, the bridges `D_i`, `D'_i` and the maps `a_i : 1 → D_i D'_i`, whose
projections `e_i = a_i a_i^*` are orthogonal and sum to `c`; `D_i` has left support `i` and `D'_i` right support
`i`. -/
structure UnitBridges (c : 𝟙_ C ⟶ 𝟙_ C) where
  /-- The indices of the partition of `c`. -/
  I : Type
  fin : Fintype I
  /-- The chosen index of the component of each index. -/
  o : I → I
  o_o : ∀ i, o (o i) = o i
  /-- The bridges `D_i` and `D'_i`. -/
  Db : I → C
  Db' : I → C
  /-- The maps `a_i : 1 → D_i D'_i`. -/
  a : ∀ i, 𝟙_ C ⟶ Db i ⊗ Db' i
  e_orth : ∀ i j, i ≠ j → (a i ≫ d.adjoint (a i)) ≫ (a j ≫ d.adjoint (a j)) = 0
  e_sum : (∑ i ∈ @Finset.univ I fin, a i ≫ d.adjoint (a i)) = c
  Db_left : ∀ i, (λ_ (Db i)).inv ≫ (a i ≫ d.adjoint (a i)) ▷ Db i ≫ (λ_ (Db i)).hom = 𝟙 (Db i)
  Db'_right : ∀ i, (ρ_ (Db' i)).inv ≫ Db' i ◁ (a i ≫ d.adjoint (a i)) ≫ (ρ_ (Db' i)).hom = 𝟙 (Db' i)

variable {c : 𝟙_ C ⟶ 𝟙_ C} (ub : UnitBridges d c)

/-- **The realized map of a bridge**: `ε ≫ G(a_i) ≫ μ⁻¹`. -/
def realA (i : ub.I) : 𝟙_ (BimCat F) ⟶ G.obj (ub.Db i) ⊗ G.obj (ub.Db' i) :=
  G.ε.hom ≫ G.map (ub.a i) ≫ (G.μ (ub.Db i) (ub.Db' i)).inv

/-- **The realized projection of a bridge** is the realization of its projection. -/
theorem realA_proj (i : ub.I) :
    realA G ub i ≫ (bimMonoidalDagger (F := F)).adjoint (realA G ub i) =
      G.ε.hom ≫ G.map (ub.a i ≫ d.adjoint (ub.a i)) ≫ G.ε.inv := by
  have e : (bimMonoidalDagger (F := F)).adjoint (realA G ub i) =
      (G.μ (ub.Db i) (ub.Db' i)).hom ≫ G.map (d.adjoint (ub.a i)) ≫ G.ε.inv := by
    rw [realA, (bimMonoidalDagger (F := F)).adjoint_comp, (bimMonoidalDagger (F := F)).adjoint_comp,
      bim_adjoint_eq, bim_adjoint_eq, bim_adjoint_eq, G.adj_μ_inv, ← G.map_adjoint, G.ε_unitary]
    simp only [Category.assoc]
  rw [e, realA, G.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **Bridges realized in bimodules** (Section 44): the realized bridges and maps of bridges of a part `c` of the unit,
at a realization sending `c` to the identity of the reference, for any letters of an original problem. -/
def UnitBridges.realize (hc : G.ε.hom ≫ G.map c ≫ G.ε.inv = 𝟙 _) {κ Λ : Type} (R : κ → BimCat F)
    (D : Λ → BimCat F) : Bridges (bimMonoidalDagger (F := F)) R D where
  I := ub.I
  fin := ub.fin
  o := ub.o
  o_o := ub.o_o
  Db i := G.obj (ub.Db i)
  Db' i := G.obj (ub.Db' i)
  a := realA G ub
  e_orth i j hij := by
    rw [realA_proj, realA_proj]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (G.map (ub.a i ≫ d.adjoint (ub.a i))), ← G.map_comp, ub.e_orth i j hij]
    simp
  e_sum := by
    simp only [realA_proj]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← map_sum, ub.e_sum, hc]
  Db_left i := by
    have h := congrArg (fun f => G.map f) (ub.Db_left i)
    simp only [G.map_comp, BimImage.map_leftUnitor_inv (G := G), G.map_whiskerRight', G.map_leftUnitor, G.map_id] at h
    rw [realA_proj, ← h]
    simp only [G.map_comp, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  Db'_right i := by
    have h := congrArg (fun f => G.map f) (ub.Db'_right i)
    simp only [G.map_comp, BimImage.map_rightUnitor_inv (G := G), G.map_whiskerLeft', G.map_rightUnitor, G.map_id] at h
    rw [realA_proj, ← h]
    simp only [G.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]

end Unit

end SymPlGH.Decision.Compile.Bal.OddCol
