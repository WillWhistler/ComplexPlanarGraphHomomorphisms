module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightResources
public import SymPlGH.Core.CaiFuMinimalParityFace

/-!
# The complement sign of a parity table after Hadamard

Complementing every output bit multiplies a Hadamard summand by the
sign of its input weight. Fixed input parity therefore gives an exact
global complement eigenvalue in the transformed right palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open scoped BigOperators Matrix

private theorem inverseHadamard_flipRow {K : Type} [Field K] [CharZero K]
    (out input : Fin 2) :
    (caiFuHadamardMatrix (F := K))⁻¹ (out + 1) input =
      (-1 : K) ^ input.val * (caiFuHadamardMatrix (F := K))⁻¹ out input := by
  fin_cases out <;> fin_cases input <;>
    norm_num [caiFuHadamardMatrix_inv, caiFuHadamardMatrix, booleanHadamardEntry]

/-- The right Hadamard image of a fixed-parity table changes by its
parity sign under simultaneous complement of the output bits. -/
theorem caiFuRightHadamard_globalComplement {K : Type} [Field K] [CharZero K]
    (f : SymPlGH.Statement.Signature K 2) (parity : Fin 2)
    (fixedParity : ∀ word, booleanHammingWeight word % 2 ≠ parity.val → f.table word = 0)
    (output : Fin f.arity → Fin 2) :
    (Holographic.rightSignature (caiFuHadamardMatrix (F := K)) f).table (fun i => output i + 1) =
      (-1 : K) ^ parity.val * (Holographic.rightSignature (caiFuHadamardMatrix (F := K)) f).table output := by
  change (∑ input : Fin f.arity → Fin 2,
    f.table input * ∏ i, (caiFuHadamardMatrix (F := K))⁻¹ (output i + 1) (input i)) =
    (-1 : K) ^ parity.val * ∑ input : Fin f.arity → Fin 2,
      f.table input * ∏ i, (caiFuHadamardMatrix (F := K))⁻¹ (output i) (input i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro input _
  by_cases degree : booleanHammingWeight input % 2 = parity.val
  · simp_rw [inverseHadamard_flipRow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hweight : (-1 : K) ^ (∑ i : Fin f.arity, (input i).val) = (-1 : K) ^ parity.val := by
      change (-1 : K) ^ booleanHammingWeight input = _
      rw [pow_eq_pow_mod _ (show (-1 : K) ^ 2 = 1 by norm_num), degree]
    rw [hweight]
    ring
  · simp [fixedParity input degree]

end SymPlGH.Bridge
