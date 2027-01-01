module

public import SymPlGH.Tensor.Symmetry.Pairs

/-!
# Direct sums of conjugate pairs

Theorem 13.32: direct sums of the normalized pairs along the simple
decompositions give exchanged cups on every object.

Let `X` and `X̄` have orthogonal decompositions `ι_j : A_j ⟶ X`, `ι'_j : Ā_j ⟶ X̄` (isometric
inclusions, mutually orthogonal, `∑ ι_j* ι_j = 1`), and let `(r_j, s_j)` be conjugate cups
for `A_j` with conjugate `Ā_j`. Then `s = ∑ (ι_j ⊗ ι'_j) s_j` and `r = ∑ (ι'_j ⊗ ι_j) r_j`
are conjugate cups for `X` (`ConjugatePair.directSum`): in each snake the middle strand
composes `ι'_j` with `ι'_k*` and the outer strands `ι_m` with `ι_k*`, so only the diagonal
terms survive, and they are the snakes of the summands.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- An orthogonal decomposition of an object by isometric inclusions. -/
structure OrthDecomp (d : MonoidalDagger C) (X : C) (n : ℕ) (A : Fin n → C) where
  ι : ∀ j, A j ⟶ X
  iso : ∀ j, ι j ≫ d.adjoint (ι j) = 𝟙 (A j)
  orth : ∀ j k, j ≠ k → ι j ≫ d.adjoint (ι k) = 0
  total : ∑ j, d.adjoint (ι j) ≫ ι j = 𝟙 X

namespace OrthDecomp

variable {X : C} {n : ℕ} {A : Fin n → C} (D : OrthDecomp d X n A)

/-- Morphisms out of a direct sum agreeing on all inclusions are equal. -/
theorem ext_left {Z : C} {f g : X ⟶ Z} (h : ∀ j, D.ι j ≫ f = D.ι j ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← D.total]
  simp only [Preadditive.sum_comp, Category.assoc, h]

end OrthDecomp

/-- The dagger of a tensor product of morphisms is the tensor product of their daggers. -/
theorem adjoint_tensorHom' {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    ← tensorHom_def']

namespace ConjugatePair

variable {X Xb : C} {n : ℕ} {A : Fin n → C}

section

variable (P : ∀ j, ConjugatePair d (A j)) (D : OrthDecomp d X n A)
  (D' : OrthDecomp d Xb n (fun j => (P j).dual))

/-- The cup `s = ∑ (ι_j ⊗ ι'_j) s_j`. -/
def sumS : 𝟙_ C ⟶ X ⊗ Xb := ∑ j, (P j).s ≫ (D.ι j ⊗ₘ D'.ι j)

/-- The cup `r = ∑ (ι'_j ⊗ ι_j) r_j`. -/
def sumR : 𝟙_ C ⟶ Xb ⊗ X := ∑ j, (P j).r ≫ (D'.ι j ⊗ₘ D.ι j)

/-- The adjoint of the summed pairing morphism is the sum of the adjoint inclusions tensored and
    composed with the adjoint pairings. -/
theorem adjoint_sumR :
    d.adjoint (sumR P D D') = ∑ j, (d.adjoint (D'.ι j) ⊗ₘ d.adjoint (D.ι j)) ≫ d.adjoint (P j).r := by
  simp only [sumR, map_sum, d.adjoint_comp, adjoint_tensorHom']

/-- The adjoint of the summed cap restricted to one component is the component cap. -/
theorem whisker_adjoint_sumR (m : Fin n) :
    Xb ◁ D.ι m ≫ d.adjoint (sumR P D D') = d.adjoint (D'.ι m) ▷ A m ≫ d.adjoint (P m).r := by
  rw [adjoint_sumR, Preadditive.comp_sum, Finset.sum_eq_single m]
  · rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, D.iso,
      tensorHom_id]
  · intro k _ hk
    rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, D.orth m k (Ne.symm hk),
      MonoidalPreadditive.tensor_zero, Limits.zero_comp]
  · intro h; exact absurd (Finset.mem_univ m) h

/-- The adjoint of the summed cap restricted on the left to one component is the component cap. -/
theorem whisker'_adjoint_sumR (m : Fin n) :
    D'.ι m ▷ X ≫ d.adjoint (sumR P D D') = (P m).dual ◁ d.adjoint (D.ι m) ≫ d.adjoint (P m).r := by
  rw [adjoint_sumR, Preadditive.comp_sum, Finset.sum_eq_single m]
  · rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, D'.iso,
      id_tensorHom]
  · intro k _ hk
    rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, D'.orth m k (Ne.symm hk),
      MonoidalPreadditive.zero_tensor, Limits.zero_comp]
  · intro h; exact absurd (Finset.mem_univ m) h

/-- The summed cup projected on the right is the component cup. -/
theorem sumS_whisker (m : Fin n) :
    sumS P D D' ≫ X ◁ d.adjoint (D'.ι m) = (P m).s ≫ D.ι m ▷ (P m).dual := by
  rw [sumS, Preadditive.sum_comp, Finset.sum_eq_single m]
  · rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, D'.iso,
      tensorHom_id]
  · intro k _ hk
    rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, D'.orth k m hk,
      MonoidalPreadditive.tensor_zero, Limits.comp_zero]
  · intro h; exact absurd (Finset.mem_univ m) h

/-- The summed cup projected on the left is the component cup. -/
theorem sumS_whisker' (m : Fin n) :
    sumS P D D' ≫ d.adjoint (D.ι m) ▷ Xb = (P m).s ≫ A m ◁ D'.ι m := by
  rw [sumS, Preadditive.sum_comp, Finset.sum_eq_single m]
  · rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, D.iso,
      id_tensorHom]
  · intro k _ hk
    rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, D.orth k m hk,
      MonoidalPreadditive.zero_tensor, Limits.comp_zero]
  · intro h; exact absurd (Finset.mem_univ m) h

end

/-- **Direct sum of conjugate pairs** along orthogonal decompositions of `X` and `X̄`. -/
def directSum (P : ∀ j, ConjugatePair d (A j)) (D : OrthDecomp d X n A)
    (D' : OrthDecomp d Xb n (fun j => (P j).dual)) : ConjugatePair d X where
  dual := Xb
  s := sumS P D D'
  r := sumR P D D'
  zig := by
    have key : ∀ m, D'.ι m ≫ ((ρ_ Xb).inv ≫ Xb ◁ sumS P D D' ≫ (α_ _ _ _).inv ≫
        d.adjoint (sumR P D D') ▷ Xb ≫ (λ_ Xb).hom) = D'.ι m := by
      intro m
      calc D'.ι m ≫ ((ρ_ Xb).inv ≫ Xb ◁ sumS P D D' ≫ (α_ _ _ _).inv ≫
            d.adjoint (sumR P D D') ▷ Xb ≫ (λ_ Xb).hom)
          = (ρ_ _).inv ≫ (P m).dual ◁ sumS P D D' ≫ (α_ _ _ _).inv ≫
            (D'.ι m ▷ X ≫ d.adjoint (sumR P D D')) ▷ Xb ≫ (λ_ Xb).hom := by
            rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
              associator_inv_naturality_left_assoc, comp_whiskerRight, Category.assoc]
        _ = (ρ_ _).inv ≫ (P m).dual ◁ (sumS P D D' ≫ d.adjoint (D.ι m) ▷ Xb) ≫ (α_ _ _ _).inv ≫
            d.adjoint (P m).r ▷ Xb ≫ (λ_ Xb).hom := by
            rw [whisker'_adjoint_sumR]
            simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
              associator_inv_naturality_middle_assoc]
        _ = (ρ_ _).inv ≫ (P m).dual ◁ (P m).s ≫ (α_ _ _ _).inv ≫ d.adjoint (P m).r ▷ (P m).dual ≫
            (λ_ _).hom ≫ D'.ι m := by
            rw [sumS_whisker', whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
              whisker_exchange_assoc, leftUnitor_naturality]
        _ = D'.ι m := by
            rw [reassoc_of% (P m).zig]; simp
    have Z : (ρ_ Xb).inv ≫ Xb ◁ sumS P D D' ≫ (α_ _ _ _).inv ≫
        d.adjoint (sumR P D D') ▷ Xb ≫ (λ_ Xb).hom = 𝟙 Xb :=
      D'.ext_left (fun m => by rw [key m, Category.comp_id])
    calc Xb ◁ sumS P D D' ≫ (α_ _ _ _).inv ≫ d.adjoint (sumR P D D') ▷ Xb
        = (ρ_ Xb).hom ≫ ((ρ_ Xb).inv ≫ Xb ◁ sumS P D D' ≫ (α_ _ _ _).inv ≫
          d.adjoint (sumR P D D') ▷ Xb ≫ (λ_ Xb).hom) ≫ (λ_ Xb).inv := by simp
      _ = _ := by rw [Z, Category.id_comp]
  zag := by
    have key : ∀ m, D.ι m ≫ ((λ_ X).inv ≫ sumS P D D' ▷ X ≫ (α_ _ _ _).hom ≫
        X ◁ d.adjoint (sumR P D D') ≫ (ρ_ X).hom) = D.ι m := by
      intro m
      calc D.ι m ≫ ((λ_ X).inv ≫ sumS P D D' ▷ X ≫ (α_ _ _ _).hom ≫
            X ◁ d.adjoint (sumR P D D') ≫ (ρ_ X).hom)
          = (λ_ _).inv ≫ sumS P D D' ▷ A m ≫ (α_ _ _ _).hom ≫
            X ◁ (Xb ◁ D.ι m ≫ d.adjoint (sumR P D D')) ≫ (ρ_ X).hom := by
            rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
              associator_naturality_right_assoc, whiskerLeft_comp, Category.assoc]
        _ = (λ_ _).inv ≫ (sumS P D D' ≫ X ◁ d.adjoint (D'.ι m)) ▷ A m ≫ (α_ _ _ _).hom ≫
            X ◁ d.adjoint (P m).r ≫ (ρ_ X).hom := by
            rw [whisker_adjoint_sumR]
            simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
              associator_naturality_middle_assoc]
        _ = (λ_ _).inv ≫ (P m).s ▷ A m ≫ (α_ _ _ _).hom ≫ A m ◁ d.adjoint (P m).r ≫
            (ρ_ _).hom ≫ D.ι m := by
            rw [sumS_whisker, comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
              ← whisker_exchange_assoc, rightUnitor_naturality]
        _ = D.ι m := by
            rw [reassoc_of% (P m).zag]; simp
    have Z : (λ_ X).inv ≫ sumS P D D' ▷ X ≫ (α_ _ _ _).hom ≫
        X ◁ d.adjoint (sumR P D D') ≫ (ρ_ X).hom = 𝟙 X :=
      D.ext_left (fun m => by rw [key m, Category.comp_id])
    calc sumS P D D' ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ d.adjoint (sumR P D D')
        = (λ_ X).hom ≫ ((λ_ X).inv ≫ sumS P D D' ▷ X ≫ (α_ _ _ _).hom ≫
          X ◁ d.adjoint (sumR P D D') ≫ (ρ_ X).hom) ≫ (ρ_ X).inv := by simp
      _ = _ := by rw [Z, Category.id_comp]

/-- The direct sum pair has the summed dual. -/
@[simp] theorem directSum_dual (P : ∀ j, ConjugatePair d (A j)) (D : OrthDecomp d X n A)
    (D' : OrthDecomp d Xb n (fun j => (P j).dual)) : (directSum P D D').dual = Xb := rfl

end ConjugatePair

end SymPlGH.Tensor.Symmetry
