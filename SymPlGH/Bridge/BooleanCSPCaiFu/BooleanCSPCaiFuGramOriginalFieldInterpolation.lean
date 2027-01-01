module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramOriginalFieldPowers
public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWHomogeneousLagrange

/-!
# Original-field interpolation of an infinite-order binary Gram

The first `m+1` positive powers of an invertible binary Gram are
projectively distinct in the basis `I,G` when no positive power is
scalar. Their exact coefficients are computed in the original field,
so homogeneous interpolation needs no characteristic roots.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix BigOperators

variable {K : Type*} [Field K]

/-- The first coordinate of the positive Gram power sampled at row `i`. -/
def binaryGramSampleIdentityCoefficient
    (G : Matrix (Fin 2) (Fin 2) K) {m : ℕ} (i : Fin (m + 1)) : K :=
  (binaryMatrixPowerPair G.trace G.det (i.val + 1)).1

/-- The Gram coordinate of the same positive power. -/
def binaryGramSampleGramCoefficient
    (G : Matrix (Fin 2) (Fin 2) K) {m : ℕ} (i : Fin (m + 1)) : K :=
  (binaryMatrixPowerPair G.trace G.det (i.val + 1)).2

/-- When no power of `G` is scalar, the Gram coefficient of each sample is nonzero. -/
theorem binaryGramSampleGramCoefficient_ne_zero
    (G : Matrix (Fin 2) (Fin 2) K)
    (noScalar : ∀ n : ℕ, 0 < n → ∀ scale : K,
      G ^ n ≠ scale • (1 : Matrix (Fin 2) (Fin 2) K))
    {m : ℕ} (i : Fin (m + 1)) :
    binaryGramSampleGramCoefficient G i ≠ 0 :=
  binaryMatrixPowerPair_second_ne_zero G noScalar (i.val + 1) (by omega)

/-- For invertible `G` with no scalar power, the sample slopes are distinct. -/
theorem binaryGramSampleSlope_injective
    (G : Matrix (Fin 2) (Fin 2) K)
    (hdet : G.det ≠ 0)
    (noScalar : ∀ n : ℕ, 0 < n → ∀ scale : K,
      G ^ n ≠ scale • (1 : Matrix (Fin 2) (Fin 2) K))
    {m : ℕ} :
    Function.Injective (fun i : Fin (m + 1) =>
      binaryGramSampleIdentityCoefficient G i /
        binaryGramSampleGramCoefficient G i) := by
  intro i j hij
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (binaryMatrixPowerPair_slopes_distinct G hdet noScalar
      (by omega : 0 < i.val + 1) (by omega : i.val + 1 < j.val + 1))
      (by simpa only [binaryGramSampleIdentityCoefficient,
        binaryGramSampleGramCoefficient] using hij)
  · exact (binaryMatrixPowerPair_slopes_distinct G hdet noScalar
      (by omega : 0 < j.val + 1) (by omega : j.val + 1 < i.val + 1))
      (by simpa only [binaryGramSampleIdentityCoefficient,
        binaryGramSampleGramCoefficient] using hij.symm)

end SymPlGH.Bridge
