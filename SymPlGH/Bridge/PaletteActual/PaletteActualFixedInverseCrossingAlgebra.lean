module

public import SymPlGH.Bridge.WeightedSwapInverse
public import SymPlGH.Bridge.PaletteActual.PaletteActualSwapWords
public import Mathlib.Tactic

/-!
# A fixed reciprocal crossing supplies inverse adjacent routes

The inverse of one weighted two-wire crossing is a reciprocal crossing.
Padding both with identity wires gives inverse adjacent matrices at
every cable width. The reverse crossing word then cancels the exact
forward word, retaining a unit scalar for each local projective inverse.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

private theorem squareTensorMatrix_mul
    (a b : ℕ)
    (first second : Matrix (Fin a → Domain d)
      (Fin a → Domain d) F)
    (third fourth : Matrix (Fin b → Domain d)
      (Fin b → Domain d) F) :
    squareTensorMatrix a b first third *
      squareTensorMatrix a b second fourth =
    squareTensorMatrix a b (first * second) (third * fourth) := by
  classical
  simp only [squareTensorMatrix_eq_reindex_kronecker]
  let e := cableAppendEquiv (d := d) a b
  change (Matrix.reindexAlgEquiv F F e) (first.kronecker third) *
    (Matrix.reindexAlgEquiv F F e) (second.kronecker fourth) =
      (Matrix.reindexAlgEquiv F F e)
        ((first * second).kronecker (third * fourth))
  rw [← map_mul]
  congr 1
  exact (Matrix.mul_kronecker_mul first second third fourth).symm

private theorem squareTensorMatrix_one
    (a b : ℕ) :
    squareTensorMatrix (F := F) (d := d) a b 1 1 = 1 := by
  classical
  rw [squareTensorMatrix_eq_reindex_kronecker]
  have hkronecker :
      (1 : Matrix (Fin a → Domain d) (Fin a → Domain d) F).kronecker
        (1 : Matrix (Fin b → Domain d) (Fin b → Domain d) F) = 1 := by
    exact Matrix.one_kronecker_one
  rw [hkronecker]
  exact (Matrix.reindexAlgEquiv F F
    (cableAppendEquiv (d := d) a b)).map_one

private theorem squareTensorMatrix_smul_first
    (a b : ℕ) (scalar : F)
    (first : Matrix (Fin a → Domain d)
      (Fin a → Domain d) F)
    (second : Matrix (Fin b → Domain d)
      (Fin b → Domain d) F) :
    squareTensorMatrix a b (scalar • first) second =
      scalar • squareTensorMatrix a b first second := by
  ext row column
  simp [squareTensorMatrix, Matrix.smul_apply, smul_eq_mul,
    mul_assoc]

private theorem squareTensorMatrix_smul_second
    (a b : ℕ) (scalar : F)
    (first : Matrix (Fin a → Domain d)
      (Fin a → Domain d) F)
    (second : Matrix (Fin b → Domain d)
      (Fin b → Domain d) F) :
    squareTensorMatrix a b first (scalar • second) =
      scalar • squareTensorMatrix a b first second := by
  ext row column
  simp [squareTensorMatrix, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem weightedSwapMatrix_scale
    (scalar : F) (weight : Domain d → Domain d → F) :
    weightedSwapMatrix (fun x y => scalar * weight x y) =
      scalar • weightedSwapMatrix weight := by
  ext row column
  simp [weightedSwapMatrix, Matrix.smul_apply, smul_eq_mul,
    mul_ite, mul_zero]

/-- Multiplying every local crossing amplitude by a fixed scalar
multiplies the padded adjacent matrix by that scalar. -/
theorem adjacentWeightedSwapMatrix_scale
    (left right : ℕ) (scalar : F)
    (weight : Domain d → Domain d → F) :
    adjacentWeightedSwapMatrix left right
        (fun x y => scalar * weight x y) =
      scalar • adjacentWeightedSwapMatrix left right weight := by
  unfold adjacentWeightedSwapMatrix
  rw [weightedSwapMatrix_scale,
    squareTensorMatrix_smul_second,
    squareTensorMatrix_smul_first]

/-- The two padded local crossings cancel exactly at every cable
width. This equation is independent of any palette realization. -/
theorem adjacentWeightedSwapMatrix_mul_reciprocal
    (left right : ℕ)
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0) :
    adjacentWeightedSwapMatrix left right weight *
      adjacentWeightedSwapMatrix left right
        (fun x y => (weight y x)⁻¹) = 1 := by
  unfold adjacentWeightedSwapMatrix
  rw [squareTensorMatrix_mul, squareTensorMatrix_mul,
    weightedSwapMatrix_mul_inverse weight hweight]
  simp only [mul_one]
  rw [squareTensorMatrix_one (F := F) (d := d) left 2]
  exact squareTensorMatrix_one (F := F) (d := d) (left + 2) right

/-- The weighted swap with reciprocal transposed weights is a left inverse of the weighted swap. -/
theorem adjacentWeightedSwapMatrix_reciprocal_mul
    (left right : ℕ)
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0) :
    adjacentWeightedSwapMatrix left right
        (fun x y => (weight y x)⁻¹) *
      adjacentWeightedSwapMatrix left right weight = 1 := by
  unfold adjacentWeightedSwapMatrix
  rw [squareTensorMatrix_mul, squareTensorMatrix_mul,
    weightedSwapMatrix_inverse_mul weight hweight]
  simp only [mul_one]
  rw [squareTensorMatrix_one (F := F) (d := d) left 2]
  exact squareTensorMatrix_one (F := F) (d := d) (left + 2) right

/-- A fixed projective reciprocal crossing is an inverse at every
adjacent cable position with the same unit scalar. -/
theorem adjacentWeightedSwapMatrix_mul_projectiveReciprocal
    (left right : ℕ)
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (scalar : Fˣ) :
    adjacentWeightedSwapMatrix left right weight *
      adjacentWeightedSwapMatrix left right
        (fun x y => (scalar : F) * (weight y x)⁻¹) =
      (scalar : F) • 1 := by
  rw [adjacentWeightedSwapMatrix_scale, Matrix.mul_smul,
    adjacentWeightedSwapMatrix_mul_reciprocal left right weight hweight]

/-- The weighted swap with scaled reciprocal weights is a scalar left inverse of the weighted swap. -/
theorem adjacentWeightedSwapMatrix_projectiveReciprocal_mul
    (left right : ℕ)
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (scalar : Fˣ) :
    adjacentWeightedSwapMatrix left right
        (fun x y => (scalar : F) * (weight y x)⁻¹) *
      adjacentWeightedSwapMatrix left right weight =
      (scalar : F) • 1 := by
  rw [adjacentWeightedSwapMatrix_scale, smul_mul_assoc,
    adjacentWeightedSwapMatrix_reciprocal_mul left right weight hweight]

/-- Actuality of the one reciprocal two-wire crossing produces the
same projective inverse certificate at every padded adjacent slot. -/
noncomputable def fixedReciprocalAdjacentCertificate
    (palette : Palette F d) {width : ℕ}
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (scalar : Fˣ)
    (hactual : weightedSwapMatrix
        (fun x y => (scalar : F) * (weight y x)⁻¹) ∈
      actualRectangularValues palette 2 2) :
    ∀ slot : AdjacentCableSlot width,
      slot.ProjectiveInverse palette weight := by
  intro slot
  refine ⟨slot.matrix (fun x y => (scalar : F) *
    (weight y x)⁻¹), slot.matrix_actual palette _ hactual,
    scalar, ?_, ?_⟩
  · cases slot with
    | mk left right hwidth =>
        cases hwidth
        exact adjacentWeightedSwapMatrix_mul_projectiveReciprocal
          left right weight hweight scalar
  · cases slot with
    | mk left right hwidth =>
        cases hwidth
        exact adjacentWeightedSwapMatrix_projectiveReciprocal_mul
          left right weight hweight scalar

private theorem adjacentWordMatrix_append
    {width : ℕ}
    (weight : Domain d → Domain d → F)
    (first second : List (AdjacentCableSlot width)) :
    adjacentWordMatrix weight (first ++ second) =
      adjacentWordMatrix weight second *
        adjacentWordMatrix weight first := by
  induction first with
  | nil => simp [adjacentWordMatrix]
  | cons slot rest ih =>
      simp only [List.cons_append, adjacentWordMatrix]
      rw [ih]
      simp [mul_assoc]

private theorem adjacentWordInverseMatrix_eq_reverseReciprocal
    (palette : Palette F d) {width : ℕ}
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (scalar : Fˣ)
    (hactual : weightedSwapMatrix
        (fun x y => (scalar : F) * (weight y x)⁻¹) ∈
      actualRectangularValues palette 2 2)
    (word : List (AdjacentCableSlot width)) :
    adjacentWordInverseMatrix weight
        (fixedReciprocalAdjacentCertificate palette weight
          hweight scalar hactual) word =
      adjacentWordMatrix
        (fun x y => (scalar : F) * (weight y x)⁻¹)
        word.reverse := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
      simp only [adjacentWordInverseMatrix, List.reverse_cons]
      rw [adjacentWordMatrix_append, ih]
      simp [adjacentWordMatrix,
        fixedReciprocalAdjacentCertificate]

private theorem fixed_reciprocal_adjacent_scalar
    (palette : Palette F d) {width : ℕ}
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (scalar : Fˣ)
    (hactual : weightedSwapMatrix
        (fun x y => (scalar : F) * (weight y x)⁻¹) ∈
      actualRectangularValues palette 2 2)
    (word : List (AdjacentCableSlot width)) :
    adjacentWordProjectiveScalar weight
        (fixedReciprocalAdjacentCertificate palette weight
          hweight scalar hactual) word =
      scalar ^ word.length := by
  induction word with
  | nil => simp [adjacentWordProjectiveScalar]
  | cons slot rest ih =>
      simp only [adjacentWordProjectiveScalar, List.length_cons]
      rw [ih]
      simp [fixedReciprocalAdjacentCertificate, pow_succ, mul_comm]

/-- The exact reversed adjacent word over a single projective
reciprocal crossing cancels the forward word, with one unit scalar
per crossing. No finite-type search is part of this theorem. -/
theorem adjacentWordMatrix_reverse_projectiveReciprocal_mul
    (palette : Palette F d) {width : ℕ}
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (scalar : Fˣ)
    (hactual : weightedSwapMatrix
        (fun x y => (scalar : F) * (weight y x)⁻¹) ∈
      actualRectangularValues palette 2 2)
    (word : List (AdjacentCableSlot width)) :
    adjacentWordMatrix
        (fun x y => (scalar : F) * (weight y x)⁻¹)
        word.reverse * adjacentWordMatrix weight word =
      ((scalar ^ word.length : Fˣ) : F) • 1 := by
  rw [← adjacentWordInverseMatrix_eq_reverseReciprocal palette
      weight hweight scalar hactual word,
    adjacentWordInverse_mul_matrix,
    fixed_reciprocal_adjacent_scalar palette weight hweight scalar
      hactual word]

end SymPlGH.Bridge
