module

public import SymPlGH.Problem.CliffordWordActions
public import SymPlGH.Core.RealProjectedSkewBlocks
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Orthogonal coordinates of a first Walsh block

Normalized single-bit characters give a rectangular isometry
on any selected group of physical bits. A matrix supported
on its projection decodes to the exact coefficient matrix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Boolean (Cube character character_symm character_unitBit character_orthogonality unitBit)
open SymPlGH.SheetSelector (bitSign)
open scoped Classical Matrix BigOperators

variable {d : ℕ} {J L : Type} [Fintype J] [Fintype L]

/-- Select normalized columns of the Walsh matrix. -/
def walshColumnIsometry (index : J ↪ Cube d) : Matrix (Cube d) J ℝ :=
  Matrix.of fun x j => (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * character (index j) x

/-- The singleton Walsh labels are distinct, even on a small cube. -/
def singletonWalshEmbedding (d : ℕ) : Fin d ↪ Cube d where
  toFun := unitBit
  inj' := by
    intro i j equal
    by_contra different
    have sameBit := congrFun equal i
    simp [unitBit,different] at sameBit

/-- The normalized isometry with the selected single-bit characters. -/
abbrev firstWalshIsometry (axis : J ↪ Fin d) : Matrix (Cube d) J ℝ :=
  walshColumnIsometry (axis.trans (singletonWalshEmbedding d))

/-- The bit sign is a singleton Walsh function. -/
theorem bitSign_eq_singletonWalsh {d : ℕ} (x : Cube d) (i : Fin d) :
    bitSign (K := ℝ) (x i) = character (unitBit i) x := by
  rw [character_symm,character_unitBit]
  rfl

private theorem walsh_normalization (d : ℕ) :
    (Real.sqrt ((2 : ℝ) ^ d))⁻¹ * (Real.sqrt ((2 : ℝ) ^ d))⁻¹ = ((2 : ℝ) ^ d)⁻¹ := by
  rw [← pow_two, inv_pow, Real.sq_sqrt (by positivity)]

omit [Fintype J] [Fintype L] in
/-- Different selected Walsh columns have zero inner product. -/
theorem walshColumnIsometry_cross_gram (left : J ↪ Cube d) (right : L ↪ Cube d)
    (i : J) (j : L) :
    ((walshColumnIsometry left)ᵀ * walshColumnIsometry right) i j =
      if left i = right j then 1 else 0 := by
  let factor := (Real.sqrt ((2 : ℝ) ^ d))⁻¹
  rw [Matrix.mul_apply]
  calc
    _ = (factor * factor) * ∑ x : Cube d, character (left i) x * character (right j) x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      change (factor * character (left i) x) * (factor * character (right j) x) = _
      ring
    _ = _ := by
      rw [character_orthogonality,show factor * factor = ((2 : ℝ) ^ d)⁻¹ from walsh_normalization d]
      split_ifs with same
      · exact inv_mul_cancel₀ (by positivity)
      · exact mul_zero _

omit [Fintype J] in
/-- The Walsh column isometry has orthonormal columns. -/
theorem walshColumnIsometry_transpose_mul (index : J ↪ Cube d) :
    (walshColumnIsometry index)ᵀ * walshColumnIsometry index = 1 := by
  ext i j
  rw [walshColumnIsometry_cross_gram,Matrix.one_apply]
  simp only [index.injective.eq_iff]

/-- The physical projection of a selected Walsh subspace. -/
def walshColumnProjection (index : J ↪ Cube d) : Matrix (Cube d) (Cube d) ℝ :=
  walshColumnIsometry index * (walshColumnIsometry index)ᵀ

/-- The Walsh column projection at `(x, y)` is `2⁻ᵈ` times the sum over `j` of the products of the
    characters of `index j` at `x` and `y`. -/
theorem walshColumnProjection_apply (index : J ↪ Cube d) (x y : Cube d) :
    walshColumnProjection index x y =
      ((2 : ℝ) ^ d)⁻¹ * ∑ j, character (index j) x * character (index j) y := by
  rw [walshColumnProjection, Matrix.mul_apply, ← walsh_normalization, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [walshColumnIsometry,Matrix.transpose_apply,Matrix.of_apply]
  ring

/-- The Walsh column projection is symmetric. -/
theorem walshColumnProjection_transpose (index : J ↪ Cube d) :
    (walshColumnProjection index)ᵀ = walshColumnProjection index := by
  simp only [walshColumnProjection,Matrix.transpose_mul,Matrix.transpose_transpose]

/-- The Walsh column projection is idempotent. -/
theorem walshColumnProjection_idempotent (index : J ↪ Cube d) :
    walshColumnProjection index * walshColumnProjection index = walshColumnProjection index := by
  unfold walshColumnProjection
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (walshColumnIsometry index)ᵀ,
    walshColumnIsometry_transpose_mul, Matrix.one_mul]

/-- Distinct Walsh column projections are orthogonal. -/
theorem walshColumnProjection_mul_eq_zero (left : J ↪ Cube d) (right : L ↪ Cube d)
    (disjoint : ∀ i j, left i ≠ right j) :
    walshColumnProjection left * walshColumnProjection right = 0 := by
  have cross : (walshColumnIsometry left)ᵀ * walshColumnIsometry right = 0 := by
    ext i j
    simp only [walshColumnIsometry_cross_gram,disjoint i j,ite_false,Matrix.zero_apply]
  unfold walshColumnProjection
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (walshColumnIsometry left)ᵀ, cross, Matrix.zero_mul, Matrix.mul_zero]

omit [Fintype J] in
/-- The first Walsh map is an isometry. -/
theorem firstWalshIsometry_transpose_mul (axis : J ↪ Fin d) :
    (firstWalshIsometry axis)ᵀ * firstWalshIsometry axis = 1 :=
  walshColumnIsometry_transpose_mul _

variable {X : Type} [Fintype X]

/-- An orthogonal rectangular chart recovers the skew coefficient
matrix, its square, and the original physical multiplication. -/
theorem skew_isometry_coefficients
    (E : Matrix X J ℝ) (isometry : Eᵀ * E = 1)
    (A : Matrix X X ℝ) (skew : Aᵀ = -A)
    (supported : (E * Eᵀ) * A * (E * Eᵀ) = A)
    (c : ℝ) (square : A * A = c • (E * Eᵀ)) :
    let α := Eᵀ * A * E
    αᵀ = -α ∧ α * α = c • 1 ∧ E * α * Eᵀ = A := by
  intro α
  let Q := E * Eᵀ
  have idem : Q * Q = Q := by
    change (E * Eᵀ) * (E * Eᵀ) = E * Eᵀ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ E, isometry, Matrix.one_mul]
  have right : A * Q = A := by
    calc
      _ = (Q * A * Q) * Q := congrArg (· * Q) supported.symm
      _ = Q * A * Q := by rw [Matrix.mul_assoc,idem]
      _ = A := supported
  refine ⟨?_,?_,?_⟩
  · simp only [α, Matrix.transpose_mul, Matrix.transpose_transpose, skew,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · have mulRead : α * α = Eᵀ * (A * Q * A) * E := by
      simp only [α,Q,Matrix.mul_assoc]
    rw [mulRead,right,square,Matrix.mul_smul, Matrix.smul_mul]
    have qRead : Eᵀ * Q * E = 1 := by
      change Eᵀ * (E * Eᵀ) * E = 1
      rw [← Matrix.mul_assoc Eᵀ E, isometry, Matrix.one_mul, isometry]
    rw [qRead]
  · calc
      _ = Q * A * Q := by simp only [α,Q,Matrix.mul_assoc]
      _ = A := supported

/-- A nonzero skew multiple of a unitary block has every
coefficient column live and one common positive squared norm. -/
theorem liveColumns_of_nonzero_skew_square
    (α : Matrix J J ℝ) (skew : αᵀ = -α) (nonzero : α ≠ 0)
    (c : ℝ) (square : α * α = c • 1) :
    0 < -c ∧ (∀ i, ∃ j, α j i ≠ 0) ∧ ∀ i, ∑ j, α j i ^ 2 = -c := by
  have reads (i : J) : (∑ j, α j i ^ 2) = -c := by
    have norm : αᵀ * α = (-c) • 1 := by
      rw [skew,Matrix.neg_mul,square,neg_smul]
    have atIndex := congrFun (congrFun norm i) i
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,
      Matrix.one_apply_eq,mul_one,smul_eq_mul,pow_two] using atIndex
  obtain ⟨i,j,live⟩ : ∃ i j, α j i ≠ 0 := by
    by_contra! equal
    apply nonzero
    ext i j
    exact equal j i
  have positive : 0 < -c := by
    rw [← reads i]
    exact (sq_pos_of_ne_zero live).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (α j i)) (Finset.mem_univ _))
  refine ⟨positive,fun i => ?_,reads⟩
  by_contra! empty
  have read := reads i
  simp only [empty,zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_const_zero] at read
  exact positive.ne' read.symm

end SymPlGH.GHStatement
