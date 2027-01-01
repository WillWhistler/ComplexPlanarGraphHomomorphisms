module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PairedSupport
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramOriginalFieldPowers

/-!
# Exact-field coordinates of the physical Lemma 2.38 chain

Every entry of the actual four-port transfer power is a polynomial
expression in the original field's two coordinates of the active
binary block. This is the source-facing input to homogeneous
interpolation of a temporary equality row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

private theorem binaryMatrixPower_apply_eq_pair
    (A : Matrix (Fin 2) (Fin 2) K) (n : ℕ) (i j : Fin 2) :
    (A ^ n) i j =
      (binaryMatrixPowerPair A.trace A.det n).1 *
          (if i = j then 1 else 0) +
        (binaryMatrixPowerPair A.trace A.det n).2 * A i j := by
  have h := congrFun (congrFun (binaryMatrixPower_eq_pair A n) i) j
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply] using h

/-- The entire physical four-port power table has Cayley–Hamilton
coordinates in the exact original field, including its zero entries. -/
theorem caiFuFourPowerBoundary_originalFieldPair
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (hsupport : CaiFuFourPairedOnly source.sourceValue)
    (n : ℕ) (bits : Fin 4 → Fin 2) :
    let A := caiFuFourOuterBlock source.sourceValue
    let pair := binaryMatrixPowerPair A.trace A.det (n + 1)
    (caiFuFourPowerBoundary caps source n).sourceValue bits =
      if bits 0 = bits 1 ∧ bits 2 = bits 3 then
        pair.1 * (if bits 0 = bits 2 then 1 else 0) +
          pair.2 * A (bits 0) (bits 2)
      else 0 := by
  dsimp only
  rw [caiFuFourPowerBoundary_completeTable caps source hsupport n bits]
  by_cases hpair : bits 0 = bits 1 ∧ bits 2 = bits 3
  · simpa [hpair] using
      (binaryMatrixPower_apply_eq_pair
        (caiFuFourOuterBlock source.sourceValue) (n + 1) (bits 0) (bits 2))
  · simp only [hpair, ↓reduceIte]

end

end SymPlGH.Bridge
