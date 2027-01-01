module

public import SymPlGH.Core.NumberFieldPositiveTraceRigidity
public import SymPlGH.Core.SpectralHermitianPowerFibres

/-!
# Spectral trace of a positive semidefinite source binary

The source-facing matrix step, reused.
The actual tagged-coupon compiler must still put every positive-power
trace of its selected binary in one fixed finitely generated group.
-/

@[expose] public section

namespace SymPlGH.UnitEquation

open scoped Matrix ComplexOrder Classical BigOperators

/-- A Hermitian matrix's positive-power trace is the sum of its
eigenvalue powers, with repeated eigenvalues appearing once per
index. -/
theorem hermitian_trace_pow_eq_sum_eigenvalues
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ)
    (hA : A.IsHermitian) (m : ℕ) :
    Matrix.trace (A ^ m) =
      ∑ i : Fin q, (hA.eigenvalues i : ℂ) ^ m := by
  rw [SymPlGH.hermitian_pow_spectral A hA m]
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp [Matrix.trace_diagonal]

/-- The zero eigenspace contributes nothing to a positive-power
trace. Thus the exact ESS input is indexed by positive eigenvalue
occurrences, even when their numerical values repeat. -/
theorem posSemidef_trace_pow_eq_positive_eigenvalue_sum
    {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ)
    (hA : A.PosSemidef) (m : ℕ) (hm : 0 < m) :
    Matrix.trace (A ^ m) =
      ∑ k : { i : Fin q // 0 < hA.isHermitian.eigenvalues i },
        (hA.isHermitian.eigenvalues k.1 : ℂ) ^ m := by
  rw [hermitian_trace_pow_eq_sum_eigenvalues A hA.isHermitian m]
  have hzero :
      (∑ k : { i : Fin q // ¬ 0 < hA.isHermitian.eigenvalues i },
        (hA.isHermitian.eigenvalues k.1 : ℂ) ^ m) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hk : hA.isHermitian.eigenvalues k.1 = 0 := by
      exact le_antisymm (le_of_not_gt k.2) (hA.eigenvalues_nonneg k.1)
    simp [hk, Nat.ne_of_gt hm]
  have hs := Fintype.sum_subtype_add_sum_subtype
    (fun i : Fin q => 0 < hA.isHermitian.eigenvalues i)
    (fun i : Fin q => (hA.isHermitian.eigenvalues i : ℂ) ^ m)
  simpa only [hzero, add_zero] using hs.symm

/-- Every Hermitian eigenvalue of a matrix obtained from a number-field
matrix through a complex embedding is algebraic over the rationals.
The proof uses its mapped characteristic polynomial, retaining the
actual source field rather than choosing a new spectral field. -/
theorem numberField_matrix_hermitian_eigenvalues_algebraic
    {K : Type*} [Field K] [NumberField K] {q : ℕ}
    (φ : K →+* ℂ) (N : Matrix (Fin q) (Fin q) K)
    (hA : (N.map φ).IsHermitian) (i : Fin q) :
    IsAlgebraic ℚ (hA.eigenvalues i : ℂ) := by
  letI : Algebra K ℂ := φ.toAlgebra
  letI : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq' (by
    ext x
    simp [RingHom.algebraMap_toAlgebra])
  letI : Algebra.IsAlgebraic ℚ K := NumberField.isAlgebraic K
  have hroot : (N.charpoly.map φ).eval (hA.eigenvalues i : ℂ) = 0 := by
    rw [← Matrix.charpoly_map, hA.charpoly_eq, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  have hAlgK : IsAlgebraic K (hA.eigenvalues i : ℂ) := by
    refine ⟨N.charpoly, N.charpoly_monic.ne_zero, ?_⟩
    simpa [Polynomial.aeval_def, Polynomial.eval_map,
      RingHom.algebraMap_toAlgebra] using hroot
  exact hAlgK.restrictScalars ℚ

/-- The matrix-level ESS exclusion for the positive semidefinite
binary. The actual source compiler
supplies the displayed fixed-group trace premise; algebraicity of
the spectral entries is stated separately here. -/
theorem numberField_posSemidef_matrix_trace_not_all_in_group
    {K : Type*} [Field K] [NumberField K]
    {q : ℕ}
    (φ : K →+* ℂ) (G : Subgroup Kˣ) (hG : G.FG)
    (A : Matrix (Fin q) (Fin q) ℂ) (hA : A.PosSemidef)
    (hAlg : ∀ i : Fin q,
      IsAlgebraic ℚ (hA.isHermitian.eigenvalues i : ℂ))
    (i j : Fin q)
    (hi : 0 < hA.isHermitian.eigenvalues i)
    (hj : 0 < hA.isHermitian.eigenvalues j)
    (hij : hA.isHermitian.eigenvalues i ≠
      hA.isHermitian.eigenvalues j) :
    ¬ ∀ m : ℕ, 0 < m → ∃ u ∈ G,
      φ (u : K) = Matrix.trace (A ^ m) := by
  let J := { k : Fin q // 0 < hA.isHermitian.eigenvalues k }
  let a : J → ℝ := fun k => hA.isHermitian.eigenvalues k.1
  have haAlg : ∀ k : J, IsAlgebraic ℚ (a k : ℂ) :=
    fun k => hAlg k.1
  have ha : ∀ k : J, 0 < a k := fun k => k.2
  have hnot : ¬ ∀ m : ℕ, 0 < m → ∃ u ∈ G,
      φ (u : K) = ∑ k : J, (1 : ℂ) * (a k : ℂ) ^ m := by
    simpa only [Nat.cast_one] using
      (numberField_positive_weighted_trace_not_all_in_group
        φ G hG a (fun _ => 1) haAlg ha (by simp)
        ⟨i, hi⟩ ⟨j, hj⟩ hij)
  intro htraces
  apply hnot
  intro m hm
  obtain ⟨u, hu, hvalue⟩ := htraces m hm
  refine ⟨u, hu, ?_⟩
  simpa only [one_mul, a, J,
    posSemidef_trace_pow_eq_positive_eigenvalue_sum A hA m hm] using hvalue

/-- Rigidity of power traces over a number field. A positive semidefinite binary is presented by its actual matrix over the fixed
number field. Two distinct positive eigenvalues rule out a single
finitely generated group containing every positive-power trace.

Algebraicity and the spectral trace formula are proved here from the
source matrix; the trace group premise is a hypothesis. -/
theorem numberField_sourceMatrix_pump_trace_not_all_in_group
    {K : Type*} [Field K] [NumberField K]
    {q : ℕ}
    (φ : K →+* ℂ) (G : Subgroup Kˣ) (hG : G.FG)
    (N : Matrix (Fin q) (Fin q) K)
    (hN : (N.map φ).PosSemidef)
    (i j : Fin q)
    (hi : 0 < hN.isHermitian.eigenvalues i)
    (hj : 0 < hN.isHermitian.eigenvalues j)
    (hij : hN.isHermitian.eigenvalues i ≠
      hN.isHermitian.eigenvalues j) :
    ¬ ∀ m : ℕ, 0 < m → ∃ u ∈ G,
      (u : K) = Matrix.trace (N ^ m) := by
  have hnot := numberField_posSemidef_matrix_trace_not_all_in_group
    φ G hG (N.map φ) hN
    (fun k => numberField_matrix_hermitian_eigenvalues_algebraic
      φ N hN.isHermitian k)
    i j hi hj hij
  intro htraces
  apply hnot
  intro m hm
  obtain ⟨u, hu, hvalue⟩ := htraces m hm
  refine ⟨u, hu, ?_⟩
  calc
    φ (u : K) = φ (Matrix.trace (N ^ m)) := congrArg φ hvalue
    _ = Matrix.trace ((N.map φ) ^ m) := by
      rw [← Matrix.map_pow, ← AddMonoidHom.map_trace]

end SymPlGH.UnitEquation
