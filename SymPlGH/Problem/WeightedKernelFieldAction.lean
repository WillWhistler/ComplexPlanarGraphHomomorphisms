module

public import SymPlGH.Problem.WeightedHadamardKernel

/-!
# Field actions on weighted Hadamard column kernels

An exact field action fixes both the forward and conjugate edge
tables and acts on the row weights. In particular the actions
sending the weights to their squares and to their conjugates
give the square and transpose support laws.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical Matrix

variable {I K : Type*} [Fintype I] [Field K]

/-- A column two-path over the coefficient field, with the conjugate
table supplied in that same field. -/
def fieldWeightedHadamardKernel (L R : Matrix I I K) (a : I → K) : Matrix I I K :=
  fun i j => ∑ x, a x * (L x i * R x j)

variable [DecidableEq I]

/-- If `L` embeds as `W` and `R` as its entrywise conjugate, the field weighted Hadamard kernel
    embeds as the complex weighted Hadamard kernel of `W` and the embedded weights. -/
theorem fieldWeightedHadamardKernel_embed
    (L R : Matrix I I K) (e : K →+* ℂ) (W : Matrix I I ℂ)
    (left : ∀ x y, e (L x y) = W x y) (right : ∀ x y, e (R x y) = star (W x y))
    (a : I → K) (i j : I) :
    e (fieldWeightedHadamardKernel L R a i j) =
      weightedHadamardKernel W (fun x => e (a x)) i j := by
  simp only [fieldWeightedHadamardKernel, weightedHadamardKernel_apply, map_sum, map_mul,
    left, right]

omit [DecidableEq I] in
/-- A field action fixing the edge tables acts just on the weight
of the unnormalised two-path. -/
theorem fieldWeightedHadamardKernel_action
    (L R : Matrix I I K) (σ : K →+* K)
    (left : ∀ x y, σ (L x y) = L x y) (right : ∀ x y, σ (R x y) = R x y)
    (a : I → K) (i j : I) :
    σ (fieldWeightedHadamardKernel L R a i j) =
      fieldWeightedHadamardKernel L R (fun x => σ (a x)) i j := by
  simp only [fieldWeightedHadamardKernel, map_sum, map_mul, left, right]

/-- If `L` and `R` embed to `W` and its conjugate and are fixed by `σ`, the embedded `σ`-image of
    the field weighted kernel is the weighted Hadamard kernel of the embedded weights. -/
theorem fieldWeightedHadamardKernel_embed_action
    (L R : Matrix I I K) (e : K →+* ℂ) (W : Matrix I I ℂ)
    (left : ∀ x y, e (L x y) = W x y) (right : ∀ x y, e (R x y) = star (W x y))
    (σ : K →+* K) (fixL : ∀ x y, σ (L x y) = L x y) (fixR : ∀ x y, σ (R x y) = R x y)
    (a : I → K) (v : I → ℂ) (read : ∀ x, e (σ (a x)) = v x)
    (i j : I) :
    e (σ (fieldWeightedHadamardKernel L R a i j)) = weightedHadamardKernel W v i j := by
  rw [fieldWeightedHadamardKernel_action L R σ fixL fixR,
    fieldWeightedHadamardKernel_embed L R e W left right]
  simp only [read]

/-- The action sending the weight to its conjugate transposes the
complex support. -/
theorem weightedHadamardKernel_symmetricSupport_of_fieldAction
    (L R : Matrix I I K) (e : K →+* ℂ) (W : Matrix I I ℂ)
    (left : ∀ x y, e (L x y) = W x y) (right : ∀ x y, e (R x y) = star (W x y))
    (σ : K →+* K) (fixL : ∀ x y, σ (L x y) = L x y) (fixR : ∀ x y, σ (R x y) = R x y)
    (a : I → K) (readConj : ∀ x, e (σ (a x)) = star (e (a x)))
    (i j : I) :
    weightedHadamardKernel W (fun x => e (a x)) i j ≠ 0 ↔
      weightedHadamardKernel W (fun x => e (a x)) j i ≠ 0 := by
  have read := fieldWeightedHadamardKernel_embed_action L R e W left right σ fixL fixR a
    (fun x => star (e (a x))) readConj i j
  rw [← weightedHadamardKernel_conjTranspose, Matrix.conjTranspose_apply] at read
  calc
    _ ↔ e (fieldWeightedHadamardKernel L R a i j) ≠ 0 := by
      rw [fieldWeightedHadamardKernel_embed L R e W left right a i j]
    _ ↔ e (σ (fieldWeightedHadamardKernel L R a i j)) ≠ 0 := by
      simp only [map_ne_zero]
    _ ↔ star (weightedHadamardKernel W (fun x => e (a x)) j i) ≠ 0 := by rw [read]
    _ ↔ _ := star_ne_zero

/-- A field action on the weights gives the corresponding positive
matrix power, up to the known Hadamard factor. -/
theorem weightedHadamardKernel_pow_succ_of_fieldAction
    (L R : Matrix I I K) (e : K →+* ℂ) (W : Matrix I I ℂ)
    (hadamard : W.IsHadamard)
    (left : ∀ x y, e (L x y) = W x y) (right : ∀ x y, e (R x y) = star (W x y))
    (σ : K →+* K) (fixL : ∀ x y, σ (L x y) = L x y) (fixR : ∀ x y, σ (R x y) = R x y)
    (a : I → K) (m : ℕ) (readPower : ∀ x, e (σ (a x)) = (e (a x)) ^ (m + 1))
    (i j : I) :
    ((weightedHadamardKernel W (fun x => e (a x))) ^ (m + 1)) i j =
      (Fintype.card I : ℂ) ^ m * e (σ (fieldWeightedHadamardKernel L R a i j)) := by
  rw [weightedHadamardKernel_pow_succ W hadamard, Matrix.smul_apply, smul_eq_mul,
    fieldWeightedHadamardKernel_embed_action L R e W left right σ fixL fixR a
      (fun x => (e (a x)) ^ (m + 1)) readPower]

/-- The action sending each weight to its square preserves the
support of the ordinary matrix square. -/
theorem weightedHadamardKernel_squareSupport_of_fieldAction
    [Nonempty I] (L R : Matrix I I K) (e : K →+* ℂ) (W : Matrix I I ℂ)
    (hadamard : W.IsHadamard)
    (left : ∀ x y, e (L x y) = W x y) (right : ∀ x y, e (R x y) = star (W x y))
    (σ : K →+* K) (fixL : ∀ x y, σ (L x y) = L x y) (fixR : ∀ x y, σ (R x y) = R x y)
    (a : I → K) (readSquare : ∀ x, e (σ (a x)) = (e (a x)) ^ 2)
    (i j : I) :
    ((weightedHadamardKernel W (fun x => e (a x))) *
      (weightedHadamardKernel W (fun x => e (a x)))) i j ≠ 0 ↔
      weightedHadamardKernel W (fun x => e (a x)) i j ≠ 0 := by
  rw [← pow_two, weightedHadamardKernel_pow_succ_of_fieldAction L R e W hadamard left right
    σ fixL fixR a 1 readSquare, ← fieldWeightedHadamardKernel_embed L R e W left right a i j]
  have cardNe : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [pow_one, mul_ne_zero_iff_left cardNe]
  simp only [map_ne_zero]

end SymPlGH.TwoSorted
