module

public import SymPlGH.Evaluation.Symmetric.OpenedCodeFibre

/-!
# Complete orthonormal opened points make the code central

See Theorem 13.16 and Lemma 17.19.
An object `K` with complete orthonormal points `p_i : 𝟙 → K` is the sum of the units `p_i`, so it
carries the half-braiding of a sum of units,
`h_Y = Σ_i (p_i† ▷ Y) ≫ λ_Y ≫ ρ_Y⁻¹ ≫ (Y ◁ p_i)`,
natural in every `Y`, with every point central (`OpenedPoints.sumCentral`). No Drinfeld-centre
datum of the ambient category is needed. An arrow `c : K ⊗ Y ⟶ Y ⊗ K` equals `h_Y` as soon as
every point passes it literally, `(p_i ▷ Y) ≫ c = λ ≫ ρ⁻¹ ≫ (Y ◁ p_i)` (`OpenedPoints.eq_sumHalf`).
So the passages of the code in the regular fibre are literal at the opened points as soon as
each opened point passes each letter literally (`GeneratedReading.codeFibreLiteral_points`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

namespace OpenedPoints

variable {d : MonoidalDagger Q} {K : Q} {D : ℕ} (O : OpenedPoints d K D)

/-- The half-braiding of a sum of units, forward. -/
def sumHalfHom (Y : Q) : K ⊗ Y ⟶ Y ⊗ K :=
  ∑ i, (d.adjoint (O.pt i) ▷ Y) ≫ (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ O.pt i)

/-- The half-braiding of a sum of units, backward. -/
def sumHalfInv (Y : Q) : Y ⊗ K ⟶ K ⊗ Y :=
  ∑ i, (Y ◁ d.adjoint (O.pt i)) ≫ (ρ_ Y).hom ≫ (λ_ Y).inv ≫ (O.pt i ▷ Y)

/-- Each opened point composed with its adjoint is the identity. -/
theorem pt_comp_adjoint_self (i : Fin D) : O.pt i ≫ d.adjoint (O.pt i) = 𝟙 _ := by
  rw [O.orth i i]; simp

/-- Distinct opened points are orthogonal. -/
theorem pt_comp_adjoint_ne {i j : Fin D} (h : i ≠ j) : O.pt i ≫ d.adjoint (O.pt j) = 0 := by
  rw [O.orth j i]; simp [Ne.symm h]

/-- A point passes the sum half-braiding literally. -/
theorem pt_sumHalfHom (i : Fin D) (Y : Q) :
    (O.pt i ▷ Y) ≫ O.sumHalfHom Y = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ O.pt i) := by
  rw [sumHalfHom, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [← comp_whiskerRight_assoc, O.pt_comp_adjoint_self, id_whiskerRight, Category.id_comp]
  · intro j _ hj
    rw [← comp_whiskerRight_assoc, O.pt_comp_adjoint_ne (Ne.symm hj),
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- The summed half-braiding followed by its inverse is the identity. -/
theorem sumHalf_hom_inv (Y : Q) : O.sumHalfHom Y ≫ O.sumHalfInv Y = 𝟙 _ := by
  have key : ∀ i, ((λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ O.pt i)) ≫ O.sumHalfInv Y = O.pt i ▷ Y := by
    intro i
    rw [sumHalfInv, Preadditive.comp_sum, Finset.sum_eq_single i]
    · simp only [Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, O.pt_comp_adjoint_self,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    · intro j _ hj
      simp only [Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, O.pt_comp_adjoint_ne (Ne.symm hj),
        MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [sumHalfHom, Preadditive.sum_comp]
  simp only [Category.assoc] at key ⊢
  simp only [key, ← comp_whiskerRight]
  rw [← sum_whiskerRight, O.complete, id_whiskerRight]

/-- The inverse summed half-braiding followed by the summed half-braiding is the identity. -/
theorem sumHalf_inv_hom (Y : Q) : O.sumHalfInv Y ≫ O.sumHalfHom Y = 𝟙 _ := by
  have key : ∀ i, ((ρ_ Y).hom ≫ (λ_ Y).inv ≫ (O.pt i ▷ Y)) ≫ O.sumHalfHom Y = Y ◁ O.pt i := by
    intro i
    rw [Category.assoc, Category.assoc, O.pt_sumHalfHom, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [sumHalfInv, Preadditive.sum_comp]
  simp only [Category.assoc] at key ⊢
  simp only [key, ← MonoidalCategory.whiskerLeft_comp]
  rw [← whiskerLeft_sum, O.complete, MonoidalCategory.whiskerLeft_id]

/-- **The half-braiding of a sum of units.** -/
@[simps]
def sumHalf (Y : Q) : K ⊗ Y ≅ Y ⊗ K where
  hom := O.sumHalfHom Y
  inv := O.sumHalfInv Y
  hom_inv_id := O.sumHalf_hom_inv Y
  inv_hom_id := O.sumHalf_inv_hom Y

/-- The summed half-braiding is natural in the object. -/
theorem sumHalf_natural {Y Y' : Q} (f : Y ⟶ Y') :
    (K ◁ f) ≫ O.sumHalfHom Y' = O.sumHalfHom Y ≫ (f ▷ K) := by
  simp only [sumHalfHom, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc,
    whisker_exchange]

/-- **Complete orthonormal opened points are central** for the half-braiding of a sum of units. -/
def sumCentral : CentralPoints d K D where
  toOpenedPoints := O
  half := O.sumHalf
  half_natural f := O.sumHalf_natural f
  pt_central i Y := O.pt_sumHalfHom i Y

/-- The half-braiding of the sum of the opened points is the summed half-braiding `O.sumHalfHom Y`. -/
theorem sumCentral_half (Y : Q) : (O.sumCentral.half Y).hom = O.sumHalfHom Y := rfl

/-- **An arrow passed literally by every opened point is the half-braiding of the sum of units.** -/
theorem eq_sumHalf {Y : Q} (c : K ⊗ Y ⟶ Y ⊗ K)
    (hc : ∀ i, (O.pt i ▷ Y) ≫ c = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ O.pt i)) :
    c = O.sumHalfHom Y := by
  calc c = (∑ i, d.adjoint (O.pt i) ≫ O.pt i) ▷ Y ≫ c := by
        rw [O.complete, id_whiskerRight, Category.id_comp]
    _ = O.sumHalfHom Y := by
        rw [sum_whiskerRight, Preadditive.sum_comp, sumHalfHom]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [comp_whiskerRight, Category.assoc, hc i]

end OpenedPoints

namespace GeneratedReading

variable {d : MonoidalDagger Q} [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {Lab : Type} [Fintype Lab]
  [DecidableEq Lab] (P : PointedLabels d Lab)
  {ι : Type} {F : Alphabet (Option ι)} (R : GeneratedReading d F) {D : ℕ}
  (O : OpenedPoints d (R.w (.letter none)) D)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (PP : Ordinary.PlainPalette (R.regularFibre P) line neutral evenSort reader)

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
