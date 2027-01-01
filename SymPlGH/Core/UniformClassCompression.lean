module

public import SymPlGH.Core.HadamardClassReaderVacuum
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Compressing a matrix on two uniform classes

The entry at the four class labels is the sum over their four
fibres, with one inverse class width for each shore.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix Kronecker

variable {I J F G A B : Type*} [Fintype I] [Fintype J] [Fintype F] [Fintype G]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The matrix of normalized class indicators in the given
original numbering. -/
abbrev numberedClassIncidence (e : I ≃ F × A) : Matrix I A ℂ :=
  (hadamardClassIncidence : Matrix (F × A) A ℂ).submatrix e id
theorem sum_incidence (e : I ≃ F × A) (a : A) (f : I → ℂ) :
    (∑ x, numberedClassIncidence e x a * f x) =
      hadamardClassScale F * ∑ x : F, f (e.symm (x,a)) := by
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  simp only [numberedClassIncidence, Matrix.submatrix_apply, Equiv.apply_symm_apply,
    hadamardClassIncidence, Matrix.of_apply, id_eq, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Contract a table against the two normalized class indicators. -/
theorem sum_pairIncidence (e : I ≃ F × A) (d : J ≃ G × B)
    (a : A) (b : B) (f : I × J → ℂ) :
    (∑ x, (numberedClassIncidence e ⊗ₖ numberedClassIncidence d) x (a,b) * f x) =
      (hadamardClassScale F * hadamardClassScale G) *
        ∑ x : F, ∑ y : G, f (e.symm (x,a),d.symm (y,b)) := by
  rw [Fintype.sum_prod_type]
  have inner (x : I) :
      (∑ y : J, (numberedClassIncidence e x a * numberedClassIncidence d y b) * f (x,y)) =
        hadamardClassScale G * (numberedClassIncidence e x a * ∑ y : G, f (x,d.symm (y,b))) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_incidence d b (fun y => f (x,y)), mul_left_comm]
  change (∑ x : I, ∑ y : J, (numberedClassIncidence e x a * numberedClassIncidence d y b) * f (x,y)) = _
  simp only [inner, ← Finset.mul_sum]
  rw [sum_incidence e a (fun x => ∑ y : G, f (x,d.symm (y,b))), ← mul_assoc,
    mul_comm (hadamardClassScale G)]

omit [Fintype I] [Fintype A] in
theorem star_incidence (e : I ≃ F × A) (x : I) (a : A) :
    star (numberedClassIncidence e x a) = numberedClassIncidence e x a := by
  change star (if (e x).2 = a then hadamardClassScale F else 0) = _
  by_cases h : (e x).2 = a <;>
    simp [numberedClassIncidence, hadamardClassIncidence, h, hadamardClassScale_adjoint]

omit [Fintype I] [Fintype J] [Fintype A] [Fintype B] in
theorem star_pairIncidence (e : I ≃ F × A) (d : J ≃ G × B)
    (x : I × J) (ab : A × B) :
    star ((numberedClassIncidence e ⊗ₖ numberedClassIncidence d) x ab) =
      (numberedClassIncidence e ⊗ₖ numberedClassIncidence d) x ab := by
  change star (numberedClassIncidence e x.1 ab.1 * numberedClassIncidence d x.2 ab.2) =
    numberedClassIncidence e x.1 ab.1 * numberedClassIncidence d x.2 ab.2
  rw [star_mul, star_incidence, star_incidence, mul_comm]


/-- Expand the two input and two output class sums without any
choice of a class representative. -/
theorem uniformClassCompression_apply (e : I ≃ F × A) (d : J ≃ G × B)
    (X : Matrix (J × I) (I × J) ℂ) (b' : B) (a' a : A) (b : B) :
    ((numberedClassIncidence d ⊗ₖ numberedClassIncidence e)ᴴ *
        (X * (numberedClassIncidence e ⊗ₖ numberedClassIncidence d))) (b',a') (a,b) =
      ((Fintype.card F : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹) *
        ∑ y' : G, ∑ x' : F, ∑ x : F, ∑ y : G,
          X (d.symm (y',b'),e.symm (x',a')) (e.symm (x,a),d.symm (y,b)) := by
  have right (out : J × I) :
      (X * (numberedClassIncidence e ⊗ₖ numberedClassIncidence d)) out (a,b) =
        (hadamardClassScale F * hadamardClassScale G) *
          ∑ x : F, ∑ y : G, X out (e.symm (x,a),d.symm (y,b)) := by
    rw [Matrix.mul_apply]
    simp_rw [mul_comm (X out _)]
    exact sum_pairIncidence e d a b (X out)
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, star_pairIncidence, right]
  simp_rw [← mul_left_comm (hadamardClassScale F * hadamardClassScale G), ← Finset.mul_sum]
  rw [sum_pairIncidence d e b' a']
  rw [← mul_assoc]
  congr 1
  calc
    _ = (hadamardClassScale F * hadamardClassScale F) *
          (hadamardClassScale G * hadamardClassScale G) := by ring
    _ = _ := by rw [hadamardClassScale_mul_self, hadamardClassScale_mul_self]

end SymPlGH.CopyPartition
