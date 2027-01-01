module

public import SymPlGH.Core.DoubleHadamardPassageChart

/-!
# Recover the two Hadamard families from their product

Read row orthogonality at fixed row class and column
orthogonality at fixed column class. The unit entries of the
other factor contribute exactly its class size.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix BigOperators

variable {D L : Type} [Fintype D] [Fintype L] [DecidableEq D] [DecidableEq L]
    [Nonempty D] [Nonempty L]
  (K : L → Matrix D D ℂ) (A : D → Matrix L L ℂ)

/-- A Hadamard table in double product coordinates has Hadamard
factors if both factors have unit entries. -/
theorem doubleHadamard_factors (full : (doubleHadamardTable K A).IsHadamard)
    (rowUnit : ∀ l x y, K l x y ∈ unitary ℂ) (columnUnit : ∀ d l m, A d l m ∈ unitary ℂ) :
    (∀ l, (K l).IsHadamard) ∧ ∀ d, (A d).IsHadamard := by
  let Dn : ℂ := Fintype.card D
  let Ln : ℂ := Fintype.card L
  have Dlive : Dn ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have Llive : Ln ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro l
    apply Matrix.IsHadamard.of_mul_conjTranspose (rowUnit l) _ (isRegular_iff_ne_zero.mpr Dlive)
    ext x y
    have read := congrArg (fun M : Matrix (D × L) (D × L) ℂ => M (x,l) (y,l)) full.mul_conjTranspose
    have term (d : D) (z : L) : doubleHadamardTable K A (x,l) (d,z) *
      star (doubleHadamardTable K A (y,l) (d,z)) = K l x d * star (K l y d) := by
      simp only [doubleHadamardTable,Matrix.of_apply,star_mul]
      calc
        _ = (K l x d * star (K l y d)) * (A d l z * star (A d l z)) := by ring
        _ = _ := by rw [Unitary.mul_star_self_of_mem (columnUnit d l z),mul_one]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,term,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
      Matrix.smul_apply,smul_eq_mul,Fintype.card_prod,Nat.cast_mul,Matrix.one_apply,Prod.mk.injEq,
      and_true] at read
    apply mul_left_cancel₀ Llive
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    exact read.trans (by dsimp only [Dn,Ln]; ring)
  · intro d
    apply (Matrix.isHadamard_conjTranspose_iff).mp
    apply Matrix.IsHadamard.of_mul_conjTranspose (A := (A d)ᴴ)
      (fun i j => Unitary.star_mem (columnUnit d j i)) _ (isRegular_iff_ne_zero.mpr Llive)
    rw [Matrix.conjTranspose_conjTranspose]
    ext l m
    have read := congrArg (fun M : Matrix (D × L) (D × L) ℂ => M (d,l) (d,m)) full.conjTranspose_mul
    have term (x : D) (z : L) : star (doubleHadamardTable K A (x,z) (d,l)) *
      doubleHadamardTable K A (x,z) (d,m) = star (A d z l) * A d z m := by
      simp only [doubleHadamardTable,Matrix.of_apply,star_mul]
      calc
        _ = (star (A d z l) * A d z m) * (K z x d * star (K z x d)) := by ring
        _ = _ := by rw [Unitary.mul_star_self_of_mem (rowUnit z x d),mul_one]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,term,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Matrix.smul_apply,smul_eq_mul,
      Fintype.card_prod,Nat.cast_mul,Matrix.one_apply,Prod.mk.injEq,true_and] at read
    apply mul_left_cancel₀ Dlive
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    exact read.trans (by dsimp only [Dn,Ln]; ring)

end SymPlGH.CopyPartition
