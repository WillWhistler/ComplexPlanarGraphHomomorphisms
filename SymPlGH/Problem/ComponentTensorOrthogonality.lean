module

public import SymPlGH.Problem.UniformNeutralQuotient
public import SymPlGH.Core.ComplexBlockOrthogonalInner

/-!
# Component orthogonality extracted from a physical tensor

Each Gram component meets every row site. Testing two distinct
components at one common site separates their inner product from
the nonzero norm of the site row and the common column multiplicity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical Matrix BigOperators

/-- In a gauged component-by-site tensor, a uniform fibre contraction
is the product of the component and site Gram entries. -/
theorem componentTensor_gram_entry
    {X Y I J S T : Type} [Fintype Y] [Fintype J] [Fintype T]
    (M : Matrix X Y ℂ) (left : X → I × S) (right : Y → J × T)
    (width : ℕ) (fibres : ∀ b, Nat.card {y : Y // right y = b} = width)
    (g : X → ℂ) (h : Y → ℂ) (hUnit : ∀ y, h y * star (h y) = 1)
    (A : Matrix I J ℂ) (W : Matrix S T ℂ)
    (read : ∀ x y, M x y = g x * A (left x).1 (right y).1 * W (left x).2 (right y).2 * h y)
    (x x' : X) :
    (M * Mᴴ) x x' = (g x * star (g x')) * ((width : ℂ) *
      ((A * Aᴴ) (left x).1 (left x').1 * (W * Wᴴ) (left x).2 (left x').2)) := by
  let term (b : J × T) := (A (left x).1 b.1 * star (A (left x').1 b.1)) *
    (W (left x).2 b.2 * star (W (left x').2 b.2))
  have entry (y : Y) : M x y * star (M x' y) = (g x * star (g x')) * term (right y) := by
    rw [read x y,read x' y]
    simp only [star_mul]
    calc
      _ = (g x * star (g x')) * term (right y) * (h y * star (h y)) := by dsimp only [term]; ring
      _ = _ := by rw [hUnit,mul_one]
  have split : (∑ b, term b) = (A * Aᴴ) (left x).1 (left x').1 *
      (W * Wᴴ) (left x).2 (left x').2 := by
    rw [Fintype.sum_prod_type, Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [Matrix.mul_apply,Finset.mul_sum]
    rfl
  calc
    _ = ∑ y, M x y * star (M x' y) := by rw [Matrix.mul_apply]; rfl
    _ = (g x * star (g x')) * (∑ y, term (right y)) := by simp only [entry,Finset.mul_sum]
    _ = _ := by rw [sum_uniformTwinFibres right width fibres,split]

/-- Tensors of different components are orthogonal. -/
theorem componentTensor_inner_zero
    {X Y I J S T : Type} [Fintype Y] [Fintype J] [Fintype T] [Nonempty S]
    (M : Matrix X Y ℂ) (left : X → I × S) (right : Y → J × T)
    (onto : Function.Surjective left)
    (width : ℕ) (positive : 0 < width)
    (fibres : ∀ b, Nat.card {y : Y // right y = b} = width)
    (g : X → ℂ) (h : Y → ℂ) (gLive : ∀ x, g x ≠ 0) (hUnit : ∀ y, h y * star (h y) = 1)
    (A : Matrix I J ℂ) (W : Matrix S T ℂ) (rowLive : ∀ s, W s ≠ 0)
    (read : ∀ x y, M x y = g x * A (left x).1 (right y).1 * W (left x).2 (right y).2 * h y)
    (orthogonal : ∀ x x', (left x).1 ≠ (left x').1 → (M * Mᴴ) x x' = 0)
    (a a' : I) (different : a ≠ a') : (A * Aᴴ) a a' = 0 := by
  let s : S := Classical.choice inferInstance
  obtain ⟨x,hx⟩ := onto (a,s)
  obtain ⟨x',hx'⟩ := onto (a',s)
  have disjoint : (left x).1 ≠ (left x').1 := by rwa [hx,hx']
  have zero := orthogonal x x' disjoint
  rw [componentTensor_gram_entry M left right width fibres g h hUnit A W read x x',hx,hx'] at zero
  have front : g x * star (g x') ≠ 0 := mul_ne_zero (gLive x) (star_ne_zero.mpr (gLive x'))
  have middle : (width : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have tail : (∑ t, W s t * star (W s t)) ≠ 0 := complex_row_self_pairing_ne_zero (W s) (rowLive s)
  have rest := (mul_eq_zero.mp zero).resolve_left front
  have product := (mul_eq_zero.mp rest).resolve_left middle
  exact (mul_eq_zero.mp product).resolve_right tail

end SymPlGH.TwoSorted
