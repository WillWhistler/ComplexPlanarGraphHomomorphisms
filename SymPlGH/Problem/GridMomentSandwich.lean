module

public import SymPlGH.Problem.Paid.PaidGridCollapse
public import PlanarHom.Boolean

/-!
# Exact moment caps on the physical grid

The two powered phase caps sum within a twin class. Multiplying
them around the supported component phase removes the endpoint
gauges. Grid equality on both ends then adds the component
character products with the common twin multiplicity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube character)
open scoped Classical BigOperators Matrix

variable {X A I : Type} [Fintype X] [Fintype A] [Fintype I] {width : ℕ}
variable (C : X ≃ A × (Fin width × I))

/-- The phase moment on one twin class of the physical grid. -/
def gridComponentMoment (gauge : X → ℂ) (n : ℕ) (a : A) (s : I) : ℂ :=
  ∑ i : Fin width, gauge (C.symm (a,i,s)) ^ n

/-- Sum over the physical fibre with exactly one component and site. -/
theorem sum_twinIndicator {K : Type} [AddCommMonoid K]
    (f : X → K) (a : A) (s : I) :
    (∑ x, if (C x).1 = a ∧ (C x).2.2 = s then f x else 0) =
      ∑ i : Fin width, f (C.symm (a,i,s)) := by
  rw [← C.symm.sum_comp (fun x => if (C x).1 = a ∧ (C x).2.2 = s then f x else 0)]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type]
  have separate (a' : A) (i : Fin width) (s' : I) :
      (if a' = a ∧ s' = s then f (C.symm (a',i,s')) else 0) =
        if a' = a then (if s' = s then f (C.symm (a',i,s')) else 0) else 0 := by
    by_cases eq : a' = a <;> simp [eq]
  simp only [separate]
  have inner (a' : A) (i : Fin width) :
      (∑ s' : I, if a' = a then (if s' = s then f (C.symm (a',i,s')) else 0) else 0) =
      if a' = a then f (C.symm (a',i,s)) else 0 := by
    split_ifs <;> simp_all
  simp only [inner]
  have outer (a' : A) :
      (∑ i : Fin width, if a' = a then f (C.symm (a',i,s)) else 0) =
      if a' = a then (∑ i : Fin width, f (C.symm (a',i,s))) else 0 := by
    split_ifs <;> simp_all
  simp only [outer,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem sum_gridIndicator {K : Type} [AddCommMonoid K] (f : X → K) (s : I) :
    (∑ x, if (C x).2.2 = s then f x else 0) =
      ∑ a : A, ∑ i : Fin width, f (C.symm (a,i,s)) := by
  rw [← C.symm.sum_comp (fun x => if (C x).2.2 = s then f x else 0)]
  simp only [Equiv.apply_symm_apply,Fintype.sum_prod_type,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- Read the two orientations of a powered same-twin phase cap. -/
theorem gridPhaseCaps_eq_moments (ω : X → ℂ) (n : ℕ) (T : Matrix X X ℂ)
    (twinRead : ∀ x y, T x y =
      if (C x).1 = (C y).1 ∧ (C x).2.2 = (C y).2.2 then (ω x * star (ω y)) ^ n else 0) :
    ∀ x, (∑ y, T y x) = star (ω x) ^ n * gridComponentMoment C ω n (C x).1 (C x).2.2 ∧
      (∑ y, T x y) = ω x ^ n * star (gridComponentMoment C ω n (C x).1 (C x).2.2) := by
  intro x
  constructor
  · calc
      _ = ∑ y, if (C y).1 = (C x).1 ∧ (C y).2.2 = (C x).2.2 then
            star (ω x) ^ n * ω y ^ n else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        rw [twinRead]
        split_ifs <;> simp [mul_pow,mul_comm]
      _ = _ := by
        rw [sum_twinIndicator C,gridComponentMoment,Finset.mul_sum]
  · calc
      _ = ∑ y, if (C y).1 = (C x).1 ∧ (C y).2.2 = (C x).2.2 then
            ω x ^ n * star (ω y) ^ n else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        rw [twinRead,eq_comm (a := (C x).1),eq_comm (a := (C x).2.2)]
        split_ifs <;> simp [mul_pow]
      _ = _ := by
        rw [sum_twinIndicator C,gridComponentMoment,star_sum,Finset.mul_sum]
        simp only [star_pow]

/-- Cancel the physical endpoint gauges on the supported phase
sandwich before summing over the grid coordinates. -/
theorem gridMomentSandwich_eq_moments (ω : X → ℂ) (n : ℕ) (T Q : Matrix X X ℂ)
    (unitPhase : ∀ x, ω x * star (ω x) = 1)
    (twinRead : ∀ x y, T x y =
      if (C x).1 = (C y).1 ∧ (C x).2.2 = (C y).2.2 then (ω x * star (ω y)) ^ n else 0)
    (componentRead : ∀ x y, Q x y =
      if (C x).1 = (C y).1 then (ω x * star (ω y)) ^ n else 0)
    (x y : X) :
    (∑ z, T z x) * Q x y * (∑ z, T y z) =
      if (C x).1 = (C y).1 then
        gridComponentMoment C ω n (C x).1 (C x).2.2 *
          star (gridComponentMoment C ω n (C y).1 (C y).2.2)
      else 0 := by
  rw [(gridPhaseCaps_eq_moments C ω n T twinRead x).1,
    (gridPhaseCaps_eq_moments C ω n T twinRead y).2,componentRead]
  split_ifs
  · calc
      _ = ((ω x * star (ω x)) ^ n) * ((ω y * star (ω y)) ^ n) *
            gridComponentMoment C ω n (C x).1 (C x).2.2 *
            star (gridComponentMoment C ω n (C y).1 (C y).2.2) := by
        simp only [mul_pow]
        ring
      _ = _ := by simp only [unitPhase,one_pow,one_mul]
  · rw [mul_zero,zero_mul]

/-- Summing a component-supported table through two grid-equality
strands counts the physical twin slots on both sides. -/
theorem gridEqualitySandwich_eq_sum {K : Type} [CommSemiring K]
    (E Q : Matrix X X K) (S : A → Matrix I I K)
    (equality : ∀ x y, E x y = if (C x).2.2 = (C y).2.2 then 1 else 0)
    (read : ∀ x y, Q x y = if (C x).1 = (C y).1 then S (C x).1 (C x).2.2 (C y).2.2 else 0)
    (x y : X) :
    (E * Q * E) x y = (width : K) ^ 2 * ∑ a, S a (C x).2.2 (C y).2.2 := by
  have first (z : X) :
      (E * Q) x z = (width : K) * S (C z).1 (C x).2.2 (C z).2.2 := by
    rw [Matrix.mul_apply]
    calc
      _ = ∑ v, if (C v).2.2 = (C x).2.2 then Q v z else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [equality]
        by_cases same : (C v).2.2 = (C x).2.2
        · rw [ite_eq_left same,ite_eq_left same.symm,one_mul]
        · rw [ite_eq_right same,ite_eq_right (Ne.symm same),zero_mul]
      _ = ∑ a : A, ∑ i : Fin width, Q (C.symm (a,i,(C x).2.2)) z := sum_gridIndicator C _ _
      _ = _ := by
        simp only [read,Equiv.apply_symm_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Matrix.mul_apply]
  calc
    _ = ∑ z, if (C z).2.2 = (C y).2.2 then
          (width : K) * S (C z).1 (C x).2.2 (C z).2.2 else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      rw [first,equality]
      split_ifs <;> simp
    _ = _ := by
      rw [sum_gridIndicator C]
      simp only [Equiv.apply_symm_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← mul_assoc,← pow_two,Finset.mul_sum]

omit [Fintype X] [Fintype A] in
/-- Read the supported moment sandwich in the character basis. -/
theorem gridMomentForm_eq_characters {d : ℕ}
    (coord : X ≃ A × (Fin width × Cube d)) (ω : X → ℂ) (n : ℕ)
    (S : Matrix X X ℂ)
    (read : ∀ x y, S x y = if (coord x).1 = (coord y).1 then
      gridComponentMoment coord ω n (coord x).1 (coord x).2.2 *
        star (gridComponentMoment coord ω n (coord y).1 (coord y).2.2)
      else 0)
    (coef : A → ℂ) (h : A → Cube d)
    (law : ∀ a s, gridComponentMoment coord ω n a s = coef a * (character (h a) s : ℂ))
    (x y : X) :
    S x y = if (coord x).1 = (coord y).1 then ((‖coef (coord x).1‖ ^ 2 : ℝ) : ℂ) *
      (character (h (coord x).1) (coord x).2.2 : ℂ) *
      (character (h (coord x).1) (coord y).2.2 : ℂ) else 0 := by
  rw [read]
  split_ifs with same
  · rw [law,law,← same]
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
    rw [Complex.ofReal_pow,← Complex.mul_conj']
    ring
  · rfl

omit [Fintype X] [Fintype A] in
/-- The positive diagonal reads the squared modulus of the
component moment coefficient. -/
theorem gridMomentForm_diagonal_eq_characterNorm {d : ℕ}
    (coord : X ≃ A × (Fin width × Cube d)) (ω : X → ℂ) (n : ℕ)
    (S : Matrix X X ℂ)
    (read : ∀ x y, S x y = if (coord x).1 = (coord y).1 then
      gridComponentMoment coord ω n (coord x).1 (coord x).2.2 *
        star (gridComponentMoment coord ω n (coord y).1 (coord y).2.2)
      else 0)
    (coef : A → ℂ) (h : A → Cube d)
    (law : ∀ a s, gridComponentMoment coord ω n a s = coef a * (character (h a) s : ℂ))
    (x : X) : S x x = ((‖coef (coord x).1‖ ^ 2 : ℝ) : ℂ) := by
  rw [gridMomentForm_eq_characters coord ω n S read coef h law,ite_eq_left rfl,mul_assoc,
    ← Complex.ofReal_mul,PlanarHom.Boolean.character_mul_self,Complex.ofReal_one,mul_one]

end SymPlGH.TwoSorted
