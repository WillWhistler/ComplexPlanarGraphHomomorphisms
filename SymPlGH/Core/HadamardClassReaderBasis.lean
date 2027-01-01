module

public import SymPlGH.Core.RankOneReaderProjectorRestriction
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Order.ConditionallyCompleteLattice.Group
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# Reader coordinates of a Hadamard class

For a fixed point of the code, the class columns are the
conjugated Hadamard columns with a common row phase. Dividing
by the square root of the class size gives an orthonormal basis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical

variable {D : Type*} [Fintype D]

/-- The positive normalization of a uniform class. -/
def hadamardClassScale (D : Type*) [Fintype D] : ℂ :=
  (((Real.sqrt (Fintype.card D : ℝ))⁻¹ : ℝ) : ℂ)

/-- The Hadamard class scale is real. -/
theorem hadamardClassScale_adjoint : star (hadamardClassScale D) = hadamardClassScale D := by
  simp [hadamardClassScale]

/-- The square of the Hadamard class scale is the inverse of `|D|`. -/
theorem hadamardClassScale_mul_self :
    hadamardClassScale D * hadamardClassScale D = (Fintype.card D : ℂ)⁻¹ := by
  unfold hadamardClassScale
  rw [← pow_two, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- The normalized class matrix at the chosen code point. -/
def hadamardClassReaderBasis (K : Matrix D D ℂ) (o : D) : Matrix D D ℂ :=
  Matrix.of (fun x j => hadamardClassScale D * (K x o * star (K x j)))

/-- The readout column at an individual code label. -/
def hadamardClassReaderColumn (K : Matrix D D ℂ) (o j : D) : Matrix D Unit ℂ :=
  Matrix.of (fun x _ => hadamardClassReaderBasis K o x j)

variable [DecidableEq D]

/-- Row phase multiplication preserves the orthogonality of the
conjugated Hadamard columns. -/
theorem hadamardClassReaderBasis_unitary (K : Matrix D D ℂ) (o : D)
    (hadamard : K.IsHadamard) :
    let U := hadamardClassReaderBasis K o
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  let U := hadamardClassReaderBasis K o
  have nonzero : (Fintype.card D : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨o⟩).ne'
  have term (x j i : D) :
      star (U x j) * U x i = (Fintype.card D : ℂ)⁻¹ * (star (K x i) * K x j) := by
    change star (hadamardClassScale D * (K x o * star (K x j))) *
        (hadamardClassScale D * (K x o * star (K x i))) = _
    simp only [star_mul, star_star, hadamardClassScale_adjoint]
    calc
      _ = (hadamardClassScale D * hadamardClassScale D) *
          (star (K x o) * K x o) * (star (K x i) * K x j) := by ring
      _ = _ := by
        rw [hadamardClassScale_mul_self, Unitary.star_mul_self_of_mem (hadamard.apply_mem x o), mul_one]
  have left : Uᴴ * U = 1 := by
    ext j i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, term, ← Finset.mul_sum]
    change (Fintype.card D : ℂ)⁻¹ * (Kᴴ * K) i j = (1 : Matrix D D ℂ) j i
    rw [hadamard.conjTranspose_mul]
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ nonzero, one_mul,
      Matrix.one_apply, eq_comm]
  exact ⟨left, mul_eq_one_comm.mp left⟩

/-- The pairings of the class columns are the coordinate pairings. -/
theorem hadamardClassReaderColumn_inner (K : Matrix D D ℂ) (o : D)
    (hadamard : K.IsHadamard) (i j : D) :
    (hadamardClassReaderColumn K o i)ᴴ * hadamardClassReaderColumn K o j =
      if i = j then 1 else 0 := by
  ext a b
  cases a
  cases b
  rw [show ((hadamardClassReaderColumn K o i)ᴴ * hadamardClassReaderColumn K o j) () () =
      ((hadamardClassReaderBasis K o)ᴴ * hadamardClassReaderBasis K o) i j from rfl,
    (hadamardClassReaderBasis_unitary K o hadamard).1]
  by_cases equal : i = j <;> simp [Matrix.one_apply, equal]

/-- The outer products of the class columns are orthogonal and resolve
the class identity. -/
theorem hadamardClassReaderColumn_projectionLaws (K : Matrix D D ℂ) (o : D)
    (hadamard : K.IsHadamard) :
    let V := hadamardClassReaderColumn K o
    let P := fun j => V j * (V j)ᴴ
    (∀ j, (P j)ᴴ = P j ∧ (P j).rank = 1) ∧
    (∀ i j, P i * P j = if i = j then P i else 0) ∧
    (∑ j, P j) = 1 := by
  let V := hadamardClassReaderColumn K o
  let P := fun j => V j * (V j)ᴴ
  have inner := hadamardClassReaderColumn_inner K o hadamard
  refine ⟨fun j => ⟨?_, ?_⟩, ?_, ?_⟩
  · simp
  · exact (unitColumnOuterProduct_rankOne (V j) (by simpa [V] using inner j j)).2
  · intro i j
    change (V i * (V i)ᴴ) * (V j * (V j)ᴴ) = _
    calc
      _ = V i * (((V i)ᴴ * V j) * (V j)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [show (V i)ᴴ * V j = if i = j then 1 else 0 from inner i j]
        by_cases same : i = j <;> simp [V, same]
  · let U₀ := hadamardClassReaderBasis K o
    ext x y
    rw [Matrix.sum_apply]
    calc
      _ = (U₀ * U₀ᴴ) x y := by
        simp only [Matrix.mul_apply, Fintype.sum_unique]
        rfl
      _ = _ := by
        have right : U₀ * U₀ᴴ = 1 := (hadamardClassReaderBasis_unitary K o hadamard).2
        rw [right]

end SymPlGH.CopyPartition
