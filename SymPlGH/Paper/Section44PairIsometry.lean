module

public import SymPlGH.Tensor.Symmetry.DirectSum
public import SymPlGH.Decision.Spaces.Words.PairReduce

/-!
# The product of two odd buffers as one isometry (Theorem 44.4, Step 1; Lemma 43.6(a))

Let `L` be the orthogonal sum of objects `A k`, and let maps `v k k' : A k ⊗ A k' ⟶ D` have
orthonormal ranges in `D`: `v k k' ≫ v† j j' = [(k, k') = (j, j')]`. Then
`J = Σ_{k,k'} (ι_k† ⊗ ι_{k'}†) ≫ v k k' : L ⊗ L ⟶ D` is an isometry (`pairIsometry_isIsometry`):
in `J ≫ J†` the cross terms vanish, and the diagonal terms sum to
`(Σ_k ι_k† ≫ ι_k) ⊗ (Σ_{k'} ι_{k'}† ≫ ι_{k'}) = 1`. In the printed alphabet this is the inclusion
of `Y⁻Y⁻` into the exchangeable wire `Ex = 1 ⊕ Y⁺ ⊕ Y⁻Y⁻`; it replaces the branching over the
summands of the second odd buffer by one map.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

theorem adjoint_tensorHom_md {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [tensorHom_def, d.adjoint_comp, d.adjoint_whiskerRight, d.adjoint_whiskerLeft, tensorHom_def']

variable {L D : C} {n : ℕ} {A : Fin n → C}

/-- The map `J = Σ_{k,k'} (ι_k† ⊗ ι_{k'}†) ≫ v k k'` from `L ⊗ L`. -/
def pairIsometry (O : OrthDecomp d L n A) (v : ∀ k k', A k ⊗ A k' ⟶ D) : L ⊗ L ⟶ D :=
  ∑ k, ∑ k', (d.adjoint (O.ι k) ⊗ₘ d.adjoint (O.ι k')) ≫ v k k'

/-- **The product of two buffers is one isometry**: if the maps `v k k'` have orthonormal ranges,
then `J` is an isometry. -/
theorem pairIsometry_isIsometry (O : OrthDecomp d L n A) (v : ∀ k k', A k ⊗ A k' ⟶ D)
    (hdiag : ∀ k k', v k k' ≫ d.adjoint (v k k') = 𝟙 _)
    (horth : ∀ k k' j j', (k, k') ≠ (j, j') → v k k' ≫ d.adjoint (v j j') = 0) :
    IsIsometry d (pairIsometry O v) := by
  unfold IsIsometry pairIsometry
  have hadj : d.adjoint (∑ k, ∑ k', (d.adjoint (O.ι k) ⊗ₘ d.adjoint (O.ι k')) ≫ v k k') =
      ∑ j, ∑ j', d.adjoint (v j j') ≫ (O.ι j ⊗ₘ O.ι j') := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [d.adjoint_comp, adjoint_tensorHom_md, d.adjoint_adjoint, d.adjoint_adjoint]
  rw [hadj, Preadditive.sum_comp]
  have hterm : ∀ k k', ((d.adjoint (O.ι k) ⊗ₘ d.adjoint (O.ι k')) ≫ v k k') ≫
      (∑ j, ∑ j', d.adjoint (v j j') ≫ (O.ι j ⊗ₘ O.ι j')) =
      (d.adjoint (O.ι k) ≫ O.ι k) ⊗ₘ (d.adjoint (O.ι k') ≫ O.ι k') := by
    intro k k'
    rw [Preadditive.comp_sum, Finset.sum_eq_single k]
    · rw [Preadditive.comp_sum, Finset.sum_eq_single k']
      · rw [Category.assoc, ← Category.assoc (v k k'), hdiag, Category.id_comp,
          tensorHom_comp_tensorHom]
      · intro j' _ hj'
        rw [Category.assoc, ← Category.assoc (v k k'), horth k k' k j' (by
          intro h; exact hj' (Prod.ext_iff.mp h).2.symm), Limits.zero_comp, Limits.comp_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      rw [Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [Category.assoc, ← Category.assoc (v k k'), horth k k' j j' (by
        intro h; exact hj (Prod.ext_iff.mp h).1.symm), Limits.zero_comp, Limits.comp_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum : ∑ k, ∑ k', (d.adjoint (O.ι k) ≫ O.ι k) ⊗ₘ (d.adjoint (O.ι k') ≫ O.ι k') =
      (∑ k, d.adjoint (O.ι k) ≫ O.ι k) ⊗ₘ (∑ k', d.adjoint (O.ι k') ≫ O.ι k') := by
    rw [CategoryTheory.sum_tensor]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [CategoryTheory.tensor_sum]
  simp only [Preadditive.sum_comp, hterm]
  rw [hsum, O.total, tensorHom_id, id_whiskerRight]

end SymPlGH.Tensor.Symmetry
