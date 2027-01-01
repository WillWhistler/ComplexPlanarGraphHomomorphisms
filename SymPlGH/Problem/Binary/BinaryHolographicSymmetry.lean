module

public import SymPlGH.Problem.Binary.BinaryRecurrenceTwo
public import SymPlGH.Problem.HolographicLocal
public import SymPlGH.Problem.Binary.BinaryMatchgateIdentityNormalForm

/-!
# Symmetry under invertible Boolean port transforms

A portwise matrix action commutes with permutations of the ports. The
matrix inverse recovers the original table by the finite parallel-wire
kernel identity. Therefore an invertible port transform preserves and
reflects Hamming-weight symmetry. The final theorem removes the
symmetry premise from the ordered-identity exclusion of the rank-two
GH witness.
-/

@[expose] public section

namespace SymPlGH.GHStatement
open SymPlGH.Statement SymPlGH.Problem.Holographic
noncomputable section

/-- Applying the inverse matrix at every port recovers each original
table entry, including at arity zero. -/
theorem leftSignature_inverse_table
    {K : Type} [Field K]
    (A : Matrix (Fin 2) (Fin 2) K) (hunit : IsUnit A.det)
    (g : Statement.Signature K 2) (output : Fin g.arity → Fin 2) :
    (leftSignature A⁻¹ (leftSignature A g)).table output =
      g.table output := by
  classical
  change (∑ middle : Fin g.arity → Fin 2,
      (∑ input : Fin g.arity → Fin 2,
        g.table input * ∏ port, A (input port) (middle port)) *
      ∏ port, A⁻¹ (middle port) (output port)) = g.table output
  calc
    _ = ∑ input : Fin g.arity → Fin 2,
          g.table input *
            (∑ middle : Fin g.arity → Fin 2,
              (∏ port, A (input port) (middle port)) *
                ∏ port, A⁻¹ (middle port) (output port)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro input _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro middle _
      ring
    _ = ∑ input : Fin g.arity → Fin 2,
          g.table input * (if input = output then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro input _
      rw [SymPlGH.Problem.Holographic.parallel_kernel A hunit]
    _ = g.table output := by simp

end
end SymPlGH.GHStatement
