module

public import SymPlGH.Core.Matrix.MatrixStochasticSpectralLimit
public import SymPlGH.Core.Matrix.MatrixClassAverageRange
public import SymPlGH.Problem.DoubleDiamondStochastic
public import SymPlGH.Problem.Native.NativeDoubleDiamondIterate

/-!
# The exact limit table of the native iterates

The stochastic classes are fixed with the interaction. Their
entry averages are taken in the original field, including the
known rational denominator of each class.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix Filter SymPlGH.Core
open scoped Classical Matrix BigOperators Topology

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The mean of the old entries in the communication class of
the chosen ordered colour pair. -/
def entryClassMean {K : Type*} [Field K] (classes : Setoid (Fin q × Fin q))
    (S : Matrix (Fin q) (Fin q) K) : Matrix (Fin q) (Fin q) K :=
  fun i j => ((matrixAverageClass classes (i,j)).card : K)⁻¹ *
    ∑ p ∈ matrixAverageClass classes (i,j), S p.1 p.2

/-- Class means of entries commute with field homomorphisms. -/
theorem entryClassMean_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (classes : Setoid (Fin q × Fin q)) (S : Matrix (Fin q) (Fin q) K) (i j : Fin q) :
    φ (entryClassMean classes S i j) = entryClassMean classes (S.map φ) i j := by
  simp only [entryClassMean,map_mul,map_inv₀,map_natCast,map_sum,Matrix.map_apply]

private theorem entryClassMean_mulVec (classes : Setoid (Fin q × Fin q))
    (S : Matrix (Fin q) (Fin q) ℝ) (i j : Fin q) :
    (matrixClassAverage classes *ᵥ fun p => S p.1 p.2) (i,j) = entryClassMean classes S i j := by
  have read := matrixClassAverage_map_mulVec (K := ℝ) classes (fun p => S p.1 p.2) (i,j)
  have same : (matrixClassAverage classes).map (algebraMap ℝ ℝ) = matrixClassAverage classes := by
    ext u v
    rfl
  rw [same] at read
  exact read

/-- The normalized real iterates converge to the exact class-sum
formula for every positive semidefinite nonnegative input return. -/
theorem exists_doubleDiamond_entryClasses (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard) (q_pos : 0 < q) (S : Matrix (Fin q) (Fin q) ℝ)
    (positive : S.PosSemidef) (nonnegative : ∀ i j, 0 ≤ S i j) :
    ∃ classes : Setoid (Fin q × Fin q), ∀ i j,
      Tendsto (fun n : ℕ => (((q : ℝ)^3)^n)⁻¹ * realDoubleDiamondIterate H S n i j)
        atTop (𝓝 (entryClassMean classes S i j)) := by
  let A := doubleDiamondPinching H
  obtain ⟨classes,converges,_,_⟩ := exists_classAverage_of_posSemidef_stochastic_powers A
    (doubleDiamondPinching_posSemidef H) (doubleDiamondPinching_doublyStochastic H hadamard)
  refine ⟨classes,fun i j => ?_⟩
  have component (n : ℕ) : (((q : ℝ)^3)^n)⁻¹ * realDoubleDiamondIterate H S n i j =
      (A^n *ᵥ fun p => S p.1 p.2) (i,j) := by
    have read := congrFun (realDoubleDiamondIterate_vector H q_pos S positive nonnegative n) (i,j)
    change realDoubleDiamondIterate H S n i j = ((q : ℝ)^3)^n * (A^n *ᵥ fun p => S p.1 p.2) (i,j) at read
    rw [read,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr q_pos.ne'))),one_mul]
  simp_rw [component,← entryClassMean_mulVec classes S i j, Matrix.mulVec,dotProduct]
  exact tendsto_finsetSum (s := Finset.univ) (fun p _ => (converges (i,j) p).mul_const (S p.1 p.2))

end SymPlGH.TwoSorted
