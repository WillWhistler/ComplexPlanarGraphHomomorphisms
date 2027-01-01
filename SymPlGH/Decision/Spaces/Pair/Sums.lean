module

public import SymPlGH.Decision.Spaces.Pair.HalfBraided
public import SymPlGH.Tensor.Symmetry.DirectSum

/-!
# Half-braidings of finite orthogonal sums

See Lemma 43.6 (`D = 1 ⊕ T⁺ ⊕ L L` is central since its
summands are). For an orthogonal decomposition of an object into finitely many
half-braided summands (`Tensor.Symmetry.OrthDecomp`), the sum of the half-braidings of the
summands restricted by the inclusions is a unitary half-braiding (`HalfBraiding.ofDecomp`);
on each summand it restricts to the half-braiding of that summand (`ofDecomp_restrict`),
and symmetry against another half-braided object holds when it holds summandwise
(`ofDecomp_symm_left`, `ofDecomp_symm_right`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.Tensor.Symmetry

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {d : MonoidalDagger K}
variable {X : K} {n : ℕ} {A : Fin n → K} (O : OrthDecomp d X n A) (h : ∀ j, HalfBraiding d (A j))

/-- The summed half-braiding. -/
def decompHb (Y : K) : X ⊗ Y ⟶ Y ⊗ X :=
  ∑ j, d.adjoint (O.ι j) ▷ Y ≫ (h j).hb Y ≫ Y ◁ O.ι j

/-- **The half-braiding of a finite orthogonal sum** of half-braided objects. -/
def HalfBraiding.ofDecomp : HalfBraiding d X where
  hb := decompHb O h
  natural f := by
    simp only [decompHb, Preadditive.comp_sum, Preadditive.sum_comp, term_natural]
  tensor Y Y' := by
    simp only [decompHb, sum_whiskerRight, whiskerLeft_sum,
      Preadditive.sum_comp, Preadditive.comp_sum, sum_tensor_term]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [O.iso j, (h j).tensor]
      simp
    · intro k _ hk
      rw [O.orth k j hk]
      simp
    · intro hj; exact absurd (Finset.mem_univ j) hj
  unit := by
    simp only [decompHb, (h _).unit]
    have e : ∀ {A' : K} (q : X ⟶ A') (i : A' ⟶ X),
        q ▷ 𝟙_ K ≫ ((ρ_ A').hom ≫ (λ_ A').inv) ≫ 𝟙_ K ◁ i = (ρ_ X).hom ≫ (q ≫ i) ≫ (λ_ X).inv :=
      fun q i => by monoidal
    simp only [e, ← Preadditive.comp_sum, ← Preadditive.sum_comp, O.total, Category.id_comp]
  unitary Y := by
    simp only [decompHb, map_sum, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
      d.adjoint_adjoint, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    have t : ∀ j k, Y ◁ d.adjoint (O.ι j) ≫ d.adjoint ((h j).hb Y) ≫ O.ι j ▷ Y ≫
        d.adjoint (O.ι k) ▷ Y ≫ (h k).hb Y ≫ Y ◁ O.ι k =
        Y ◁ d.adjoint (O.ι j) ≫ d.adjoint ((h j).hb Y) ≫ (O.ι j ≫ d.adjoint (O.ι k)) ▷ Y ≫
          (h k).hb Y ≫ Y ◁ O.ι k := fun j k => by simp
    simp only [t]
    rw [Finset.sum_comm]
    rw [show (∑ y, ∑ x, Y ◁ d.adjoint (O.ι y) ≫ d.adjoint ((h y).hb Y) ≫
        (O.ι y ≫ d.adjoint (O.ι x)) ▷ Y ≫ (h x).hb Y ≫ Y ◁ O.ι x) =
        ∑ y, Y ◁ (d.adjoint (O.ι y) ≫ O.ι y) from Finset.sum_congr rfl fun j _ => by
      rw [Finset.sum_eq_single j]
      · rw [O.iso j]; simp [reassoc_of% (h j).unitary]
      · intro k _ hk; rw [O.orth j k (Ne.symm hk)]; simp
      · intro hj; exact absurd (Finset.mem_univ j) hj]
    rw [← whiskerLeft_sum, O.total, MonoidalCategory.whiskerLeft_id]
  unitary' Y := by
    simp only [decompHb, map_sum, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
      d.adjoint_adjoint, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    have t : ∀ j k, d.adjoint (O.ι j) ▷ Y ≫ (h j).hb Y ≫ Y ◁ O.ι j ≫ Y ◁ d.adjoint (O.ι k) ≫
        d.adjoint ((h k).hb Y) ≫ O.ι k ▷ Y =
        d.adjoint (O.ι j) ▷ Y ≫ (h j).hb Y ≫ Y ◁ (O.ι j ≫ d.adjoint (O.ι k)) ≫
          d.adjoint ((h k).hb Y) ≫ O.ι k ▷ Y := fun j k => by simp
    simp only [t]
    rw [Finset.sum_comm]
    rw [show (∑ x, ∑ y, d.adjoint (O.ι x) ▷ Y ≫ (h x).hb Y ≫ Y ◁ (O.ι x ≫ d.adjoint (O.ι y)) ≫
        d.adjoint ((h y).hb Y) ≫ O.ι y ▷ Y) = ∑ x, (d.adjoint (O.ι x) ≫ O.ι x) ▷ Y from
      Finset.sum_congr rfl fun j _ => by
      rw [Finset.sum_eq_single j]
      · rw [O.iso j]; simp [reassoc_of% (h j).unitary']
      · intro k _ hk; rw [O.orth j k (Ne.symm hk)]; simp
      · intro hj; exact absurd (Finset.mem_univ j) hj]
    rw [← sum_whiskerRight, O.total, id_whiskerRight]

/-- The half-braiding of an orthogonal decomposition is the decomposition half-braiding. -/
theorem ofDecomp_hb (Y : K) : (HalfBraiding.ofDecomp O h).hb Y = decompHb O h Y := rfl

/-- On a summand the summed half-braiding is the half-braiding of the summand. -/
theorem ofDecomp_restrict (j : Fin n) (Y : K) :
    O.ι j ▷ Y ≫ (HalfBraiding.ofDecomp O h).hb Y = (h j).hb Y ≫ Y ◁ O.ι j := by
  simp only [ofDecomp_hb, decompHb, Preadditive.comp_sum]
  have t : ∀ k, O.ι j ▷ Y ≫ d.adjoint (O.ι k) ▷ Y ≫ (h k).hb Y ≫ Y ◁ O.ι k =
      (O.ι j ≫ d.adjoint (O.ι k)) ▷ Y ≫ (h k).hb Y ≫ Y ◁ O.ι k := fun k => by simp
  simp only [t]
  rw [Finset.sum_eq_single j]
  · rw [O.iso j]; simp
  · intro k _ hk; rw [O.orth j k (Ne.symm hk)]; simp
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- If the summands' half braidings are left inverse to those of `Y`, so is the half braiding of
    the sum. -/
theorem ofDecomp_symm_left {Y : K} (hY : HalfBraiding d Y)
    (s : ∀ j, (h j).hb Y ≫ hY.hb (A j) = 𝟙 _) :
    (HalfBraiding.ofDecomp O h).hb Y ≫ hY.hb X = 𝟙 _ := by
  simp only [ofDecomp_hb, decompHb, Preadditive.sum_comp, Category.assoc, hY.natural,
    reassoc_of% (s _)]
  rw [show (∑ j, d.adjoint (O.ι j) ▷ Y ≫ O.ι j ▷ Y) = ∑ j, (d.adjoint (O.ι j) ≫ O.ι j) ▷ Y from
    Finset.sum_congr rfl fun j _ => by simp]
  rw [← sum_whiskerRight, O.total, id_whiskerRight]

/-- If the summands' half braidings are right inverse to those of `Y`, so is the half braiding of
    the sum. -/
theorem ofDecomp_symm_right {Y : K} (hY : HalfBraiding d Y)
    (s : ∀ j, hY.hb (A j) ≫ (h j).hb Y = 𝟙 _) :
    hY.hb X ≫ (HalfBraiding.ofDecomp O h).hb Y = 𝟙 _ := by
  simp only [ofDecomp_hb, decompHb, Preadditive.comp_sum]
  have n : ∀ j, hY.hb X ≫ d.adjoint (O.ι j) ▷ Y ≫ (h j).hb Y ≫ Y ◁ O.ι j =
      Y ◁ (d.adjoint (O.ι j) ≫ O.ι j) := fun j => by
    rw [← Category.assoc, ← hY.natural, Category.assoc, reassoc_of% (s j),
      MonoidalCategory.whiskerLeft_comp]
  simp only [n]
  rw [← whiskerLeft_sum, O.total, MonoidalCategory.whiskerLeft_id]

end SymPlGH.Decision.Spaces.Pair
