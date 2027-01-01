module

public import SymPlGH.Core.Rational.RationalRowDenominatorClearing
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam

/-!
# Bit length of a bounded integer determinant

Mathlib's absolute-value determinant bound is converted to the
canonical binary encoding used by the exact Gaussian machine. This
applies to every square minor of a globally cleared input matrix.
-/

@[expose] public section

namespace SymPlGH.Core

open SymPlGH

/-- The bit size of `k!` is at most `k` times the bit size of `k` plus one. -/
theorem factorial_bitSize_le (k : ℕ) :
    natBitEncoding.size k.factorial ≤
      k * natBitEncoding.size k + 1 := by
  calc
    natBitEncoding.size k.factorial ≤
        natBitEncoding.size (k ^ k) :=
      natBitEncoding_size_mono k.factorial_le_pow
    _ ≤ k * Nat.size k + 1 :=
      natBitEncoding_size_pow_le k k
    _ = k * natBitEncoding.size k + 1 := by
      rw [natBitEncoding_size_eq_natSize]

/-- A bit size bound for the determinant of an integer matrix. -/
theorem integerMatrix_det_bitSize_le
    (k entryBound : ℕ) (A : Matrix (Fin k) (Fin k) ℤ)
    (hentry : ∀ row column,
      intBitEncoding.size (A row column) ≤ entryBound) :
    natBitEncoding.size A.det.natAbs ≤
      natBitEncoding.size k.factorial +
        k * (entryBound + 1) + 1 := by
  have hentryNat : ∀ row column,
      (A row column).natAbs < 2 ^ entryBound := by
    intro row column
    have hsize :
        Nat.size (A row column).natAbs ≤ entryBound := by
      rw [← natBitEncoding_size_eq_natSize]
      exact (natAbs_size_le_intBitEncoding
        (A row column)).trans (hentry row column)
    exact (Nat.lt_size_self _).trans_le
      (Nat.pow_le_pow_right (by omega) hsize)
  have hentryAbs : ∀ row column,
      (AbsoluteValue.abs : AbsoluteValue ℤ ℤ)
          (A row column) ≤
        (2 ^ entryBound : ℤ) := by
    intro row column
    change |A row column| ≤ (2 ^ entryBound : ℤ)
    have hcast : ((A row column).natAbs : ℤ) ≤
        ((2 ^ entryBound : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_of_lt (hentryNat row column)
    simpa only [Int.natCast_natAbs, Nat.cast_pow,
      Nat.cast_ofNat] using hcast
  have hdet :
      |A.det| ≤
        (k.factorial : ℤ) * (2 ^ entryBound : ℤ) ^ k := by
    simpa [nsmul_eq_mul] using
      (Matrix.det_le (A := A)
        (abv := AbsoluteValue.abs)
        (x := (2 ^ entryBound : ℤ)) hentryAbs)
  have hnat :
      A.det.natAbs ≤ k.factorial * (2 ^ entryBound) ^ k := by
    have hcast : ((A.det.natAbs : ℕ) : ℤ) ≤
        ((k.factorial * (2 ^ entryBound) ^ k : ℕ) : ℤ) := by
      simpa only [Int.natCast_natAbs, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat] using hdet
    exact_mod_cast hcast
  have hmono :=
    natBitEncoding_size_mono hnat
  have hmul :=
    natBitEncoding_size_mul_le
      k.factorial ((2 ^ entryBound) ^ k)
  have hpow :=
    natBitEncoding_size_pow_le (2 ^ entryBound) k
  rw [Nat.size_pow] at hpow
  omega

/-- The bit size of the determinant of an integer matrix is polynomially bounded. -/
theorem integerMatrix_det_bitSize_le_poly
    (k entryBound : ℕ) (A : Matrix (Fin k) (Fin k) ℤ)
    (hentry : ∀ row column,
      intBitEncoding.size (A row column) ≤ entryBound) :
    natBitEncoding.size A.det.natAbs ≤
      k * (natBitEncoding.size k + entryBound + 1) + 2 := by
  have hdet := integerMatrix_det_bitSize_le
    k entryBound A hentry
  have hfactorial := factorial_bitSize_le k
  simp only [Nat.mul_add] at *
  omega

/-- A quadratic bit size bound for the determinant of an integer matrix. -/
theorem integerMatrix_det_bitSize_le_square
    (k sourceBits : ℕ) (A : Matrix (Fin k) (Fin k) ℤ)
    (horder : k ≤ sourceBits)
    (hentry : ∀ row column,
      intBitEncoding.size (A row column) ≤
        2 + 2 * sourceBits) :
    natBitEncoding.size A.det.natAbs ≤
      8 * (sourceBits + 1) ^ 2 := by
  have hdet :=
    integerMatrix_det_bitSize_le_poly
      k (2 + 2 * sourceBits) A hentry
  have hsize :
      natBitEncoding.size k ≤ sourceBits := by
    rw [natBitEncoding_size_eq_natSize]
    exact (natSize_le_self k).trans horder
  have hproduct1 :
      k * natBitEncoding.size k ≤
        sourceBits * sourceBits :=
    Nat.mul_le_mul horder hsize
  have hproduct2 :
      k * sourceBits ≤
        sourceBits * sourceBits :=
    Nat.mul_le_mul_right sourceBits horder
  nlinarith

end SymPlGH.Core
