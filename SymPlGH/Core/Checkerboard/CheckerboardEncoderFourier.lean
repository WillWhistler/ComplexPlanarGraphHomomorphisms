module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# The two Fourier reads of the checkerboard encoder

The source crossing uses one Hadamard table with a row phase.
Exchanging the two left indices gives a second Hadamard read of
the same transformed columns. Both reads use the colour count
as their exact normalization.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {C X : Type*} [Fintype C] [DecidableEq C]
variable {K : Type*} [Field K] [StarRing K]

private theorem phase_diagonal (u : C → K) (unit : ∀ y, u y ∈ unitary K) :
    (Matrix.diagonal u)ᴴ * Matrix.diagonal u = 1 ∧
      Matrix.diagonal u * (Matrix.diagonal u)ᴴ = 1 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  constructor
  · rw [← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext y
    exact Unitary.star_mul_self_of_mem (unit y)
  · rw [← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext y
    exact Unitary.mul_star_self_of_mem (unit y)

/-- Multiplication of the columns by unitary phases preserves
the two Hadamard resolutions. -/
theorem checkerboardHadamard_mul_phase {H : Matrix C C K} (hadamard : H.IsHadamard)
    (u : C → K) (unit : ∀ y, u y ∈ unitary K) :
    (H * Matrix.diagonal u).IsHadamard := by
  obtain ⟨left, right⟩ := phase_diagonal u unit
  constructor
  · intro i j
    rw [Matrix.mul_diagonal]
    exact mul_mem (hadamard.apply_mem i j) (unit j)
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal u),
      right, Matrix.one_mul, hadamard.mul_conjTranspose]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Hᴴ,
      hadamard.conjTranspose_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, left]

/-- The entry at `(x,y)` is `H x y * star (H b y)`. -/
def checkerboardEncoderPhase (H : Matrix C C K) (b : C) : Matrix C C K :=
  H * Matrix.diagonal (fun y => star (H b y))

/-- The encoder phase at base `b` has entry `H x y * conj (H b y)`. -/
theorem checkerboardEncoderPhase_apply (H : Matrix C C K) (b x y : C) :
    checkerboardEncoderPhase H b x y = H x y * star (H b y) :=
  Matrix.mul_diagonal _ _ _ _

/-- The encoder phase of a Hadamard matrix is Hadamard. -/
theorem checkerboardEncoderPhase_hadamard {H : Matrix C C K} (hadamard : H.IsHadamard) (b : C) :
    (checkerboardEncoderPhase H b).IsHadamard :=
  checkerboardHadamard_mul_phase hadamard _ (fun y => Unitary.star_mem (hadamard.apply_mem b y))

/-- Hold `x` fixed and vary `b` in the same phase coefficient. -/
def checkerboardEncoderExchangedPhase (H : Matrix C C K) (x : C) : Matrix C C K :=
  Hᵀᴴ * Matrix.diagonal (fun y => H x y)

/-- The exchanged phase at `x` has entry `(b, y)` equal to the checkerboard encoder phase at `(b,
    x, y)`. -/
theorem checkerboardEncoderExchangedPhase_apply (H : Matrix C C K) (x b y : C) :
    checkerboardEncoderExchangedPhase H x b y = checkerboardEncoderPhase H b x y := by
  simp only [checkerboardEncoderExchangedPhase, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, checkerboardEncoderPhase_apply]
  exact mul_comm _ _

/-- For a Hadamard matrix, the exchanged phase of the checkerboard encoder is again Hadamard. -/
theorem checkerboardEncoderExchangedPhase_hadamard {H : Matrix C C K} (hadamard : H.IsHadamard) (x : C) :
    (checkerboardEncoderExchangedPhase H x).IsHadamard :=
  checkerboardHadamard_mul_phase hadamard.transpose.conjTranspose _ (hadamard.apply_mem x)

/-- Convert the encoder columns to the left coordinates read at
the other input of the source crossing. -/
def checkerboardEncoderTransform (H : Matrix C C K) (E : Matrix X C K) (b : C) : Matrix X C K :=
  (Fintype.card C : K)⁻¹ • (E * (checkerboardEncoderPhase H b)ᴴ)

/-- The encoder transform at `(b, x)` and row `i` is `|C|⁻¹ ∑_z E(i, z) · conj(φ_{b,x}(z))`, the
    average of the encoder entries against the conjugate encoder phases. -/
theorem checkerboardEncoderTransform_apply (H : Matrix C C K) (E : Matrix X C K)
    (b x : C) (i : X) :
    checkerboardEncoderTransform H E b i x =
      (Fintype.card C : K)⁻¹ * ∑ z, E i z * star (checkerboardEncoderPhase H b x z) := by
  simp only [checkerboardEncoderTransform, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

/-- The encoder transform read at a fixed left colour `x`. -/
def checkerboardEncoderAtLeft (H : Matrix C C K) (E : Matrix X C K) (x : C) : Matrix X C K :=
  Matrix.of fun i b => checkerboardEncoderTransform H E b i x

/-- The left encoder is the normalised product with the exchanged phase. -/
theorem checkerboardEncoderAtLeft_eq (H : Matrix C C K) (E : Matrix X C K) (x : C) :
    checkerboardEncoderAtLeft H E x = (Fintype.card C : K)⁻¹ •
      (E * (checkerboardEncoderExchangedPhase H x)ᴴ) := by
  ext i b
  simp only [checkerboardEncoderAtLeft, Matrix.of_apply, checkerboardEncoderTransform_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    checkerboardEncoderExchangedPhase_apply]

variable [CharZero K]

/-- Multiplying the encoder transform by the encoder phase recovers the encoder. -/
theorem checkerboardEncoderTransform_mul {H : Matrix C C K} (hadamard : H.IsHadamard)
    (E : Matrix X C K) (b : C) :
    checkerboardEncoderTransform H E b * checkerboardEncoderPhase H b = E := by
  have size : (Fintype.card C : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨b⟩).ne'
  rw [checkerboardEncoderTransform, Matrix.smul_mul, Matrix.mul_assoc,
    (checkerboardEncoderPhase_hadamard hadamard b).conjTranspose_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ size, one_smul]

/-- For a Hadamard matrix the checkerboard phases cancel. -/
theorem checkerboardPhase_cancel {U : Matrix C C K} (hadamard : U.IsHadamard)
    (A B : Matrix X C K) (c : C) (equal : A * U = B * U) : A = B := by
  have size : (Fintype.card C : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨c⟩).ne'
  have same := congrArg (fun T : Matrix X C K =>
    (Fintype.card C : K)⁻¹ • (T * Uᴴ)) equal
  simpa only [Matrix.mul_assoc, hadamard.mul_conjTranspose,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ size, one_smul] using same

/-- For a Hadamard matrix `H`, the left checkerboard encoder of `E` at `x` times the exchanged
    phase at `x` is `E`. -/
theorem checkerboardEncoderAtLeft_mul {H : Matrix C C K} (hadamard : H.IsHadamard)
    (E : Matrix X C K) (x : C) :
    checkerboardEncoderAtLeft H E x * checkerboardEncoderExchangedPhase H x = E := by
  have size : (Fintype.card C : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  rw [checkerboardEncoderAtLeft_eq, Matrix.smul_mul, Matrix.mul_assoc,
    (checkerboardEncoderExchangedPhase_hadamard hadamard x).conjTranspose_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ size, one_smul]

/-- Hold the left coordinate fixed and use the second phase
matrix to read every original colour column. -/
theorem checkerboardEncoderTransform_exchanged {H : Matrix C C K} (hadamard : H.IsHadamard)
    (E : Matrix X C K) (x y : C) :
    ∑ b, checkerboardEncoderPhase H b x y • (checkerboardEncoderTransform H E b).col x = E.col y := by
  funext i
  have value := congrFun (congrFun (checkerboardEncoderAtLeft_mul hadamard E x) i) y
  simpa only [Matrix.mul_apply, checkerboardEncoderAtLeft, Matrix.of_apply,
    checkerboardEncoderExchangedPhase_apply, Finset.sum_apply, Matrix.col_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm] using value

end SymPlGH.CopyPartition
