module

public import SymPlGH.Core.Matrix.MatrixCablePassage
public import SymPlGH.Core.CopyExchangeProjection
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Star.Pi
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Blocks of a passage natural for coordinate COPY

The COPY product gives the orthogonal idempotent multiplication
law for each output probe label. The unitary row resolution then
makes each block Hermitian.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical

variable {P X : Type*} [Fintype P] [Fintype X] [DecidableEq P] [DecidableEq X]

omit [Fintype P] in
private theorem coordinateProduct_apply (k : P) (bc : P×P) :
    (coordinateCopy (C := P))ᴴ k bc = if bc = (k,k) then 1 else 0 := by
  by_cases h : bc = (k,k) <;> simp [coordinateCopy, h]

/-- Coordinate COPY is natural precisely when the blocks at
each output label have the coordinate product law. -/
theorem matrixPassNatural_copyProduct_iff (R : Matrix (X×P) (P×X) ℂ) :
    MatrixPassNatural (successiveCablePassage R R) R (coordinateCopy (C := P))ᴴ ↔
      ∀ k b c, passageBlock R k b * passageBlock R k c = if b = c then passageBlock R k b else 0 := by
  rw [matrixPassNatural_iff_block]
  have input (k b c : P) :
      (∑ w : P, (coordinateCopy (C := P))ᴴ w (b,c) • passageBlock R k w) =
        if b = c then passageBlock R k b else 0 := by
    simp only [coordinateProduct_apply]
    by_cases same : b = c
    · subst c
      simp only [ite_true]
      rw [Finset.sum_eq_single b]
      · simp
      · intro j _ off
        rw [ite_eq_right (fun he => off (congrArg Prod.fst he).symm),zero_smul]
      · simp
    · simp only [same,ite_false]
      apply Finset.sum_eq_zero
      intro a _
      rw [ite_eq_right (fun h => same ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)),zero_smul]
  have output (k b c : P) :
      (∑ w : P×P, (coordinateCopy (C := P))ᴴ k w • passageBlock (successiveCablePassage R R) w (b,c)) =
        passageBlock R k b * passageBlock R k c := by
    simp only [coordinateProduct_apply]
    rw [Finset.sum_eq_single (k,k)]
    · simp only [ite_true,one_smul,passageBlock_successiveCablePassage]
    · intro i _ off
      rw [ite_eq_right off,zero_smul]
    · simp
  constructor
  · intro h k b c
    exact (output k b c).symm.trans ((h k (b,c)).symm.trans (input k b c))
  · rintro h k ⟨b,c⟩
    rw [input,output,h]

/-- Naturality of the COPY product gives the product law of its
corresponding passage blocks. -/
theorem passageBlock_mul_of_copyNatural
    (R : Matrix (X×P) (P×X) ℂ)
    (natural : MatrixPassNatural (successiveCablePassage R R) R (coordinateCopy (C := P))ᴴ)
    (k b c : P) :
    passageBlock R k b * passageBlock R k c = if b = c then passageBlock R k b else 0 :=
  (matrixPassNatural_copyProduct_iff R).mp natural k b c

/-- The unitary row equation gives the adjoint resolution on
each fixed output probe label. -/
theorem passageBlock_adjointRowResolution
    (R : Matrix (X×P) (P×X) ℂ) (coiso : R*Rᴴ=1) (k : P) :
    ∑ j, passageBlock R k j * (passageBlock R k j)ᴴ = 1 := by
  ext x y
  have h := congrFun (congrFun coiso (x,k)) (y,k)
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Matrix.one_apply,Prod.mk.injEq,and_true] at h
  simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,passageBlock] using h

/-- Product naturality and unitarity give Hermitian idempotents,
without a separate assumption on the matrix corners. -/
theorem passageBlock_projection_of_copyNatural
    (R : Matrix (X×P) (P×X) ℂ) (coiso : R*Rᴴ=1)
    (natural : MatrixPassNatural (successiveCablePassage R R) R (coordinateCopy (C := P))ᴴ)
    (k a : P) : (passageBlock R k a).IsHermitian ∧ IsIdempotentElem (passageBlock R k a) := by
  let B := passageBlock R k a
  have mul (j : P) : B * passageBlock R k j = if a = j then B else 0 :=
    passageBlock_mul_of_copyNatural R natural k a j
  have product : B = B * Bᴴ := by
    calc
      _ = B * (∑ j, passageBlock R k j * (passageBlock R k j)ᴴ) := by
        rw [passageBlock_adjointRowResolution R coiso,Matrix.mul_one]
      _ = ∑ j, (if a = j then B else 0) * (passageBlock R k j)ᴴ := by
        simp only [Matrix.mul_sum,← Matrix.mul_assoc,mul]
      _ = _ := by simp [ite_mul,B]
  refine ⟨?_,?_⟩
  · change Bᴴ = B
    conv_lhs => rw [product]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,← product]
  · exact (mul a).trans (ite_eq_left rfl)

end SymPlGH.CopyPartition
