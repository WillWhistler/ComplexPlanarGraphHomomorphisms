module

public import SymPlGH.Problem.Projecting.ProjectingSpiderSpectral

/-!
# Regular slices of a projecting half

This packages the matrix hypotheses. The extra scale is the chosen positive square root of the order,
expressed by its algebraic and conjugation equations. The commuting
slice condition is the projecting-half condition. The elementary
identities below precede construction of a joint eigenbasis.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open scoped BigOperators Matrix

/-- A projecting half: a `q × q` matrix with a scale, subject to the projecting identities. -/
structure ProjectingHalf (q : ℕ) where
  H : Matrix (Fin q) (Fin q) ℂ
  scale : ℂ
  order_ge_two : 2 ≤ q
  scale_sq : scale ^ 2 = (q : ℂ)
  scale_real : star scale = scale
  symmetric : ∀ a b : Fin q, H a b = H b a
  diagonal_one : ∀ a : Fin q, H a a = 1
  row_hadamard : H * H.conjTranspose =
    (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)
  entry_unit : ∀ a b : Fin q,
    H a b * star (H a b) = 1
  slices_commute : ∀ a b : Fin q,
    Commute (triangleSlice H scale a)
      (triangleSlice H scale b)

variable {q : ℕ} (P : ProjectingHalf q)

/-- The triangle slice of a projecting half at a first colour. -/
noncomputable def ProjectingHalf.slice
    (first : Fin q) : Matrix (Fin q) (Fin q) ℂ :=
  triangleSlice P.H P.scale first

/-- The scale of a projecting half is nonzero. -/
theorem ProjectingHalf.scale_ne_zero : P.scale ≠ 0 := by
  have hqNat : 0 < q := by
    have h := P.order_ge_two
    omega
  have hq : (q : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hqNat
  intro hzero
  have hqzero : (q : ℂ) = 0 := by
    simpa [hzero] using P.scale_sq.symm
  exact hq hqzero

/-- The matrix of a projecting half has orthogonal columns of squared norm `q`. -/
theorem ProjectingHalf.column_hadamard :
    P.H.conjTranspose * P.H =
      (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) :=
  columnHadamard_of_row P.H
    (by
      have h := P.order_ge_two
      omega) P.row_hadamard

/-- Each slice of a projecting half is unitary. -/
theorem ProjectingHalf.slice_unitary_right
    (first : Fin q) :
    P.slice first * (P.slice first).conjTranspose = 1 :=
  triangleSlice_unitary_right P.H P.scale
    P.scale_ne_zero P.scale_real P.scale_sq
    P.row_hadamard P.entry_unit first

/-- Every slice of a projecting half is an isometry. -/
theorem ProjectingHalf.slice_unitary_left
    (first : Fin q) :
    (P.slice first).conjTranspose * P.slice first = 1 :=
  triangleSlice_unitary_left P.H P.scale
    P.scale_ne_zero P.scale_real P.scale_sq
    P.row_hadamard P.entry_unit first

/-- The row sums of slice `first` are the scale on row `first` and 0 on the other rows. -/
theorem ProjectingHalf.slice_sum
    (first inner : Fin q) :
    (∑ second : Fin q, (P.slice first) inner second) =
      if first = inner then P.scale else 0 :=
  triangleSlice_sum P.H P.scale
    P.scale_ne_zero P.scale_sq P.row_hadamard
    P.diagonal_one first inner

/-- The slices sum to the scale times the identity. -/
theorem ProjectingHalf.sum_slices
    (inner second : Fin q) :
    (∑ first : Fin q, (P.slice first) inner second) =
      if inner = second then P.scale else 0 :=
  sum_triangleSlice P.H P.scale
    P.scale_ne_zero P.scale_sq P.column_hadamard
    P.diagonal_one inner second

/-- The slices of a projecting half commute. -/
theorem ProjectingHalf.slice_commute
    (first second : Fin q) :
    Commute (P.slice first) (P.slice second) :=
  P.slices_commute first second

end SymPlGH.ProjectingSpider
