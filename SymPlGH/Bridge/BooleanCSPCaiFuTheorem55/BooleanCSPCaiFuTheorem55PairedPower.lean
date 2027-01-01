module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55FourPortPowerBoundary

/-!
# The two-state block of four-port transfer powers

The first normal form of Cai–Fu Lemma 2.38 has support only when
each adjacent port pair is constant. Its four-state transfer matrix
therefore has one active two-state block, the outer block used in
the paper's Jordan/Vandermonde argument.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K]

/-- Only equal-bit pairs occur on each side of the ordered transfer. -/
def CaiFuFourPairedOnly (table : (Fin 4 → Fin 2) → K) : Prop :=
  ∀ bits, bits 0 ≠ bits 1 ∨ bits 2 ≠ bits 3 → table bits = 0

omit [Field K] in
/-- The paired diagonal entries of the four-port transfer matrix are the outer block entries. -/
@[simp] theorem caiFuFourTransferMatrix_paired_entry
    (table : (Fin 4 → Fin 2) → K) (i j : Fin 2) :
    caiFuFourTransferMatrix table (i,i) (j,j) =
      caiFuFourOuterBlock table i j := by
  fin_cases i <;> fin_cases j <;>
    rfl

private theorem caiFuFourTransferMatrix_mixed_row_zero
    (table : (Fin 4 → Fin 2) → K)
    (hsupport : CaiFuFourPairedOnly table)
    (i j : Fin 2) (hij : i ≠ j) (col : Fin 2 × Fin 2) :
    caiFuFourTransferMatrix table (i,j) col = 0 := by
  exact hsupport ![i,j,col.2,col.1] (Or.inl hij)

/-- The active paired-bit block of every positive transfer power is
exactly the corresponding power of the outer two-by-two block. No
eigenvalue or nonsingularity assumption is needed. -/
theorem caiFuFourTransferMatrix_power_paired_entry
    (table : (Fin 4 → Fin 2) → K)
    (hsupport : CaiFuFourPairedOnly table)
    (n : ℕ) (i j : Fin 2) :
    (caiFuFourTransferMatrix table ^ (n + 1)) (i,i) (j,j) =
      (caiFuFourOuterBlock table ^ (n + 1)) i j := by
  let M := caiFuFourTransferMatrix table
  let A := caiFuFourOuterBlock table
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
      have h01 : M (0,1) (j,j) = 0 :=
        caiFuFourTransferMatrix_mixed_row_zero table hsupport 0 1 (by decide) (j,j)
      have h10 : M (1,0) (j,j) = 0 :=
        caiFuFourTransferMatrix_mixed_row_zero table hsupport 1 0 (by decide) (j,j)
      calc
        (M ^ (n + 1 + 1)) (i,i) (j,j) =
            ∑ k : Fin 2 × Fin 2,
              (M ^ (n + 1)) (i,i) k * M k (j,j) := by
          rw [pow_succ, Matrix.mul_apply]
        _ = (M ^ (n + 1)) (i,i) (0,0) * M (0,0) (j,j) +
              (M ^ (n + 1)) (i,i) (1,1) * M (1,1) (j,j) := by
          simp [Fintype.sum_prod_type, Fin.sum_univ_two, h01, h10]
        _ = (A ^ (n + 1)) i 0 * A 0 j +
              (A ^ (n + 1)) i 1 * A 1 j := by
          rw [ih i 0, ih i 1]
          simp only [M, A, caiFuFourTransferMatrix_paired_entry]
        _ = (A ^ (n + 1 + 1)) i j := by
          rw [pow_succ A (n + 1), Matrix.mul_apply, Fin.sum_univ_two]

/-- The actual planar chain has the paper's exact two-state matrix
power on its paired external assignments. -/
theorem caiFuFourPowerBoundary_paired_entry
    {palette : Palette K 2}
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (hsupport : CaiFuFourPairedOnly source.sourceValue)
    (n : ℕ) (i j : Fin 2) :
    (caiFuFourPowerBoundary caps source n).sourceValue
        ![i,i,j,j] =
      (caiFuFourOuterBlock source.sourceValue ^ (n + 1)) i j := by
  have hmatrix := caiFuFourPowerBoundary_matrix caps source n
  have h := congrFun (congrFun hmatrix (i,i)) (j,j)
  exact h.trans
    (caiFuFourTransferMatrix_power_paired_entry
      source.sourceValue hsupport n i j)

end SymPlGH.Bridge
