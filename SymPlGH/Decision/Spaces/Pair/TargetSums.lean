module

public import SymPlGH.Decision.Spaces.Pair.Sums
public import SymPlGH.Literature.CompactOpeningDaggerKaroubi
public import SymPlGH.Core.IdempotentCompletionMonoidal

/-!
# Orthogonal sums of self-adjoint ranges

See Section 43: the target is closed under sums and orthogonal ranges. If the
target has orthogonal decompositions of every finite family of objects (`HasOrthSums`),
then so do its self-adjoint ranges: the range of the block-diagonal projection
`∑ ι_j* p_j ι_j` with the inclusions `p_j ι_j` (`rangeDecomp`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

variable (d : MonoidalDagger C) in
/-- **Orthogonal sums** of every finite family of objects. -/
def HasOrthSums : Prop := ∀ (n : ℕ) (A : Fin n → C), ∃ X : C, Nonempty (OrthDecomp d X n A)

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger C}

variable (d) in
instance : (projectionProperty d.toComplexDagger).IsMonoidal := DaggerKaroubi.projection_monoidal d

local notation "P" => DaggerKaroubi d.toComplexDagger

/-- The underlying map of a finite sum of maps is the sum of the underlying maps. -/
theorem fullHom_sum {X Y : P} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

section Decomp

variable {n : ℕ} {B : Fin n → DaggerKaroubi d.toComplexDagger} {X : C} (O : OrthDecomp d X n (fun j => (B j).obj.X))

/-- The block-diagonal projection. -/
def blockProj : X ⟶ X := ∑ j, d.adjoint (O.ι j) ≫ (B j).obj.p ≫ O.ι j

/-- Each summand inclusion followed by the block projection is its range projection followed by the
    inclusion. -/
theorem ι_blockProj (j : Fin n) : O.ι j ≫ blockProj O = (B j).obj.p ≫ O.ι j := by
  simp only [blockProj, Preadditive.comp_sum]
  rw [Finset.sum_eq_single j]
  · rw [← Category.assoc, O.iso j, Category.id_comp]
  · intro k _ hk; rw [← Category.assoc, O.orth j k (Ne.symm hk), Limits.zero_comp]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The block projection is idempotent. -/
theorem blockProj_idem : blockProj O ≫ blockProj O = blockProj O := by
  nth_rewrite 1 [blockProj]
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, Category.assoc, ι_blockProj, reassoc_of% (B j).obj.idem]

/-- The block projection is self-adjoint. -/
theorem blockProj_adjoint : d.adjoint (blockProj O) = blockProj O := by
  simp only [blockProj, map_sum, d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : d.adjoint (B j).obj.p = (B j).obj.p := (B j).property
  rw [hp]

/-- The sum of the ranges. -/
def sumObj : P := ⟨⟨X, blockProj O, blockProj_idem O⟩, blockProj_adjoint O⟩

/-- The inclusion of a range into the sum. -/
def sumι (j : Fin n) : B j ⟶ sumObj O :=
  ObjectProperty.homMk (⟨(B j).obj.p ≫ O.ι j, by
    change (B j).obj.p ≫ ((B j).obj.p ≫ O.ι j) ≫ blockProj O = (B j).obj.p ≫ O.ι j
    rw [Category.assoc, ι_blockProj]
    simp only [reassoc_of% (B j).obj.idem]⟩ : (B j).obj ⟶ (sumObj O).obj)

/-- **The orthogonal sum of ranges** in the self-adjoint ranges. -/
def rangeDecomp : OrthDecomp (DaggerKaroubi.monoidalDagger d) (sumObj O) n B where
  ι := sumι O
  iso j := by
    apply ObjectProperty.hom_ext; apply Karoubi.hom_ext
    change ((B j).obj.p ≫ O.ι j) ≫ d.adjoint ((B j).obj.p ≫ O.ι j) = (B j).obj.p
    rw [d.adjoint_comp, show d.adjoint (B j).obj.p = (B j).obj.p from (B j).property,
      Category.assoc, ← Category.assoc (O.ι j), O.iso j, Category.id_comp, (B j).obj.idem]
  orth j k hjk := by
    apply ObjectProperty.hom_ext; apply Karoubi.hom_ext
    change ((B j).obj.p ≫ O.ι j) ≫ d.adjoint ((B k).obj.p ≫ O.ι k) = 0
    rw [d.adjoint_comp, Category.assoc, ← Category.assoc (O.ι j), O.orth j k hjk,
      Limits.zero_comp, Limits.comp_zero]
  total := by
    apply ObjectProperty.hom_ext; apply Karoubi.hom_ext
    rw [fullHom_sum, Karoubi.sum_hom]
    change ∑ j, d.adjoint ((B j).obj.p ≫ O.ι j) ≫ (B j).obj.p ≫ O.ι j = blockProj O
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [d.adjoint_comp, show d.adjoint (B j).obj.p = (B j).obj.p from (B j).property,
      Category.assoc, ← Category.assoc (B j).obj.p, (B j).obj.idem]

end Decomp

/-- **The self-adjoint ranges have orthogonal sums** when the target has. -/
theorem range_has_orth_sums (sums : HasOrthSums d) (n : ℕ) (B : Fin n → P) :
    ∃ S : P, Nonempty (OrthDecomp (DaggerKaroubi.monoidalDagger d) S n B) := by
  obtain ⟨X, ⟨O⟩⟩ := sums n (fun j => (B j).obj.X)
  exact ⟨sumObj O, ⟨rangeDecomp O⟩⟩

end SymPlGH.Decision.Spaces.Pair
