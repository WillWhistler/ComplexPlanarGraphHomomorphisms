module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55OppositeFlipAlgebra

/-!
# Literal planar four-port transfer powers

Cai–Fu Lemma 2.38 replaces each equality-four row by a chain of
copies of one four-port signature. The ordered `x1 x2,x4 x3`
transfer matrix below records the source port orientation. The
planar two-copy contraction constructs every power as an
actual all-right boundary, including one copy at exponent one.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Full ordered four-by-four transfer matrix. The column pair is
`(x4,x3)`, exactly the convention in Cai–Fu Lemma 2.38. -/
def caiFuFourTransferMatrix
    (table : (Fin 4 → Fin 2) → K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  fun row col => table ![row.1,row.2,col.2,col.1]

/-- One actual planar pair contraction multiplies the two ordered
transfer matrices. The second boundary is half-turned so that its
input ports meet the first boundary in the right order. -/
theorem caiFuFourTransferMatrix_pair_rotate
    (caps : ActualEqualityCaps palette)
    (first second : PaletteFormalBoundary palette
      (fun _ : Fin 4 => false)) :
    caiFuFourTransferMatrix
      (caiFuLemma46QuaternaryPair first (caiFuFourRotateTwo second)
        (caps.cap false) (caps.cap false)).sourceValue =
      caiFuFourTransferMatrix first.sourceValue *
        caiFuFourTransferMatrix second.sourceValue := by
  have hcap (a b : Fin 2) :
      (caps.cap false).sourceValue ![a,b] =
        if a = b then 1 else 0 := by
    simpa using congrFun (caps.value false) ![a,b]
  ext row col
  obtain ⟨x,y⟩ := row
  obtain ⟨u,v⟩ := col
  change (caiFuLemma46QuaternaryPair first (caiFuFourRotateTwo second)
      (caps.cap false) (caps.cap false)).sourceValue ![x,y,v,u] = _
  rw [caiFuLemma46QuaternaryPair_copyValue _ _ _ _ hcap hcap]
  simp_rw [caiFuFourRotateTwo_value]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

/-- `power n` contains `n+1` literal copies of the same source
four-port boundary, joined through unit equality caps. -/
def caiFuFourPowerBoundary
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) :
    ℕ → PaletteFormalBoundary palette (fun _ : Fin 4 => false)
  | 0 => source
  | n + 1 =>
      caiFuLemma46QuaternaryPair (caiFuFourPowerBoundary caps source n)
        (caiFuFourRotateTwo source) (caps.cap false) (caps.cap false)

/-- Every physical chain has exactly the `(n+1)`st matrix power;
this statement includes singular matrices and zero entries. -/
theorem caiFuFourPowerBoundary_matrix
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (n : ℕ) :
    caiFuFourTransferMatrix
      (caiFuFourPowerBoundary caps source n).sourceValue =
      (caiFuFourTransferMatrix source.sourceValue) ^ (n + 1) := by
  induction n with
  | zero => simp [caiFuFourPowerBoundary]
  | succ n ih =>
      rw [caiFuFourPowerBoundary,
        caiFuFourTransferMatrix_pair_rotate, ih]
      exact (pow_succ (caiFuFourTransferMatrix source.sourceValue) (n + 1)).symm

end

end SymPlGH.Bridge
