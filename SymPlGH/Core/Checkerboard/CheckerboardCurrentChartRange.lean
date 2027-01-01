module

public import SymPlGH.Core.Checkerboard.CheckerboardCurrentChartGram

/-!
# The common range of the two checkerboard current charts

The row and column charts have support in the same component
rectangles. The right chart is onto their full coordinate space
when the component widths equal the number of current atoms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix

variable {C M S : Type*} [Fintype C] [DecidableEq C] [Fintype M] [DecidableEq M]
  [DecidableEq S]

/-- The right isometry spans the component rectangles. Its row at
each rectangle position has normalized squared length. -/
theorem checkerboardCurrentChartRange_andRowNorm_of_components
    (component : C → S) (p : S ≃ S) (scale : ℂ) (J : Matrix (C × C) M ℂ)
    (width : ∀ s, Fintype.card {c : C // component c = s} = Fintype.card M)
    (support : ∀ a b m, component a ≠ p (component b) → J (a, b) m = 0)
    (iso : (checkerboardCurrentRightChart scale J)ᴴ * checkerboardCurrentRightChart scale J = 1) :
    (∀ v : C × M → ℂ, ∃ u : M × C → ℂ,
      checkerboardCurrentRightChart scale J *ᵥ u = checkerboardCurrentLeftChart scale J *ᵥ v) ∧
    ∀ a b, let v (g : M) := J (a,b) g
      star v ⬝ᵥ v = 0 ∨ (star scale * scale) * (star v ⬝ᵥ v) = 1 := by
  let K := {x : C × C // component x.1 = p (component x.2)}
  let R := checkerboardCurrentRightChart scale J
  let L := checkerboardCurrentLeftChart scale J
  let A : Matrix K (M × C) ℂ := R.submatrix Subtype.val id
  have card : Fintype.card (M × C) = Fintype.card K := by
    let e : K ≃ Σ b : C, {a : C // component a = p (component b)} :=
      { toFun := fun x => ⟨x.val.2, ⟨x.val.1, x.property⟩⟩
        invFun := fun x => ⟨(x.2.val, x.1), x.2.property⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma, Fintype.card_prod]
    simp only [width, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_comm]
  have outsideR (a b : C) (i : M × C) (outside : component a ≠ p (component b)) : R (a,b) i = 0 := by
    simp only [R, checkerboardCurrentRightChart, Matrix.smul_apply, Matrix.of_apply,
      support a b i.1 outside, ite_self, smul_zero]
  have outsideL (a b : C) (i : C × M) (outside : component a ≠ p (component b)) : L (a,b) i = 0 := by
    simp only [L, checkerboardCurrentLeftChart, Matrix.smul_apply, Matrix.of_apply,
      support a b i.2 outside, ite_self, smul_zero]
  have restrictedIso : Aᴴ * A = 1 := by
    ext i j
    have full := congrArg (fun B : Matrix (M × C) (M × C) ℂ => B i j) iso
    change (∑ x : C × C, star (R x i) * R x j) = _ at full
    change (∑ x : K, star (R x.val i) * R x.val j) = _
    have vanish : (∑ x : {x : C × C // component x.1 ≠ p (component x.2)},
        star (R x.val i) * R x.val j) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      rw [outsideR x.val.1 x.val.2 j x.property, mul_zero]
    have sum := Fintype.sum_subtype_add_sum_subtype
      (p := fun x : C × C => component x.1 = p (component x.2))
      (fun x => star (R x i) * R x j)
    rw [vanish, add_zero] at sum
    exact sum.trans full
  have onto : A * Aᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.card_eq.mp card).some).mp restrictedIso
  constructor
  · intro v
    let w : K → ℂ := fun x => (L *ᵥ v) x.val
    refine ⟨Aᴴ *ᵥ w, ?_⟩
    change R *ᵥ (Aᴴ *ᵥ w) = L *ᵥ v
    funext ⟨a,b⟩
    by_cases on : component a = p (component b)
    · change (A *ᵥ (Aᴴ *ᵥ w)) ⟨(a,b),on⟩ = w ⟨(a,b),on⟩
      rw [Matrix.mulVec_mulVec, onto, Matrix.one_mulVec]
    · simp only [Matrix.mulVec_apply, dotProduct, Matrix.row, outsideR a b _ on, outsideL a b _ on,
        zero_mul, Finset.sum_const_zero]
  · intro a b v
    by_cases on : component a = p (component b)
    · right
      let k : K := ⟨(a,b),on⟩
      have norm := congrArg (fun B : Matrix K K ℂ => B k k) onto
      change (∑ i : M × C, R (a,b) i * star (R (a,b) i)) = (1 : Matrix K K ℂ) k k at norm
      have term (g : M) (j : C) : R (a,b) (g,j) * star (R (a,b) (g,j)) =
          if j = b then (star scale * scale) * (star (v g) * v g) else 0 := by
        by_cases same : j = b
        · subst j
          simp only [R, checkerboardCurrentRightChart, Matrix.smul_apply, smul_eq_mul,
            Matrix.of_apply, ite_true, star_mul, v]
          ring
        · simp [R, checkerboardCurrentRightChart, same]
      rw [Matrix.one_apply_eq] at norm
      simpa only [Fintype.sum_prod_type, term, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.mul_sum, dotProduct, Pi.star_apply] using norm
    · left
      simp only [dotProduct, Pi.star_apply, v, support _ _ _ on, star_zero, zero_mul, Finset.sum_const_zero]

/-- The spatial unitary's component permutation and the block
support and diagonals of the saturated code atoms give the
right isometry and the common coordinate range. -/
theorem checkerboardCurrentCharts_andRowNorm_of_atoms
    (component : C → S) (p : S ≃ S) (width : ∀ s, Fintype.card {c : C // component c = s} = Fintype.card M)
    {scale : ℂ} (live : scale ≠ 0) (weight : ℂ) (W : Matrix C C ℂ)
    (iso : Wᴴ * W = 1) (wSupport : ∀ a b, component a ≠ p (component b) → W a b = 0)
    (P : M → Matrix C C ℂ) (pSupport : ∀ g a b, component a ≠ component b → P g a b = 0)
    (orthogonal : ∀ g h, (P g)ᴴ * P h = if g = h then P g else 0)
    (diagonal : ∀ g b, (star weight * weight) * P g b b = (star scale * scale)⁻¹) :
    let J : Matrix (C × C) M ℂ := Matrix.of fun (a,b) g => weight * (W * P g) a b
    let R := checkerboardCurrentRightChart scale J
    let L := checkerboardCurrentLeftChart scale J
    Rᴴ * R = 1 ∧ (∀ v : C × M → ℂ, ∃ u : M × C → ℂ, R *ᵥ u = L *ᵥ v) ∧
      ∀ a b, let v (g : M) := J (a,b) g
        star v ⬝ᵥ v = 0 ∨ (star scale * scale) * (star v ⬝ᵥ v) = 1 := by
  let J : Matrix (C × C) M ℂ := Matrix.of fun (a,b) g => weight * (W * P g) a b
  have support (a b : C) (g : M) (off : component a ≠ p (component b)) : J (a,b) g = 0 := by
    change weight * (W * P g) a b = 0
    rw [Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]
    intro k _
    by_cases same : component k = component b
    · rw [wSupport a k (by rwa [same]), zero_mul]
    · rw [pSupport g k b same, mul_zero]
  have isometry := checkerboardCurrentRightChart_isometry_of_atoms live weight W iso P orthogonal diagonal
  exact ⟨isometry, checkerboardCurrentChartRange_andRowNorm_of_components component p scale J width support isometry⟩

end SymPlGH.CopyPartition
