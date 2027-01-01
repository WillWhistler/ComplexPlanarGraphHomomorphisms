module

public import SymPlGH.Core.HadamardClassCodeReader
public import SymPlGH.Core.UniformPointCopyCompression

/-!
# Class incidence and the neutral COPY contraction

At the chosen point the reader projects onto the span of
the normalized class indicators. A coordinate COPY placed
on the reader leg contracts its diagonal, which is the same
reciprocal class size at every label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {D L : Type*} [Fintype D] [DecidableEq L]

/-- Place each class basis vector as a normalized constant column
on its fine class. -/
def hadamardClassIncidence : Matrix (D × L) L ℂ :=
  Matrix.of fun x l => if x.2 = l then hadamardClassScale D else 0

variable [Fintype L]

/-- The normalized class indicators are orthonormal. -/
theorem hadamardClassIncidence_isometry [Nonempty D] :
    (hadamardClassIncidence (D := D) (L := L))ᴴ *
      hadamardClassIncidence (D := D) (L := L) = 1 := by
  let J : Matrix (D × L) L ℂ := hadamardClassIncidence
  have card : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := D))
  ext l k
  change (∑ x : D × L, star (J x l) * J x k) = (1 : Matrix L L ℂ) l k
  rw [Fintype.sum_prod_type]
  by_cases same : l = k
  · subst k
    have read (a : D) (b : L) : star (J (a, b) l) * J (a, b) l =
        if b = l then (Fintype.card D : ℂ)⁻¹ else 0 := by
      by_cases eq : b = l <;> simp [J, hadamardClassIncidence, eq,
        hadamardClassScale_adjoint, hadamardClassScale_mul_self]
    simp only [read, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ card, Matrix.one_apply]
  · have read (a : D) (b : L) : star (J (a, b) l) * J (a, b) k = 0 := by
      by_cases eq : b = l
      · subst b
        simp [J, hadamardClassIncidence, same]
      · simp [J, hadamardClassIncidence, eq]
    simp only [read, Finset.sum_const_zero, Matrix.one_apply, same, ite_false]

variable [DecidableEq D]

section

variable {X : Type*} [Fintype X] [DecidableEq X]

local notation "IX" => (1 : Matrix X X ℂ)
local notation "ID" => (1 : Matrix D D ℂ)
local notation "copy" => (coordinatePairCopy : Matrix (X × X) X ℂ)

end

end SymPlGH.CopyPartition
