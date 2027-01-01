module

public import SymPlGH.Evaluation.Odd.Record.ComplexRootReading
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# A minimal central idempotent of the reference (Theorem 15.1, the root `h`)

See Section 14.

The left multiplications by central elements of a reference with `ReferenceLaws` form a commutative
subalgebra of matrices closed under the conjugate transpose (`centralAlg`). Take a nonzero
self-adjoint idempotent `E` of least rank in it. A self-adjoint `H` of the subalgebra with `H E = H`
is a multiple of `E` (`eq_smul_of_minimal`): the spectral projections of `H` are polynomials in `H`
(Lagrange interpolation on the eigenvalues of the spectral theorem), hence in the subalgebra; one of
them has nonzero product with `E`, which is a subprojection of `E` and so equals `E` by minimality
of the rank (`rank_lt_of_lt`). Splitting a central `z` into self-adjoint parts gives `z e = c e`
for `E = L_e`: `exists_minimal_central_idem`, the input `hmin` of `rootReadingLaws`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix Polynomial

variable {C : ComplexRecordData}

/-- Left multiplication is additive. -/
theorem leftMul_add (a b : Fin C.rdim → ℂ) : C.leftMul (a + b) = C.leftMul a + C.leftMul b := by
  ext i j
  simp only [leftMul, of_apply, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left multiplication is homogeneous. -/
theorem leftMul_smul (c : ℂ) (a : Fin C.rdim → ℂ) : C.leftMul (c • a) = c • C.leftMul a := by
  ext i j
  simp only [leftMul, of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Right multiplication is additive. -/
theorem rightMul_add (a b : Fin C.rdim → ℂ) : C.rightMul (a + b) = C.rightMul a + C.rightMul b := by
  ext i j
  simp only [rightMul, of_apply, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Right multiplication is homogeneous. -/
theorem rightMul_smul (c : ℂ) (a : Fin C.rdim → ℂ) : C.rightMul (c • a) = c • C.rightMul a := by
  ext i j
  simp only [rightMul, of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Left multiplication by the unit is the identity. -/
theorem leftMul_unit_eq_one (laws : C.ReferenceLaws) : C.leftMul C.unit = 1 := by
  ext i j
  simp only [leftMul, of_apply, Matrix.one_apply]
  rw [← laws.unit_mul i j]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Right multiplication by the unit is the identity. -/
theorem rightMul_unit_eq_one (laws : C.ReferenceLaws) : C.rightMul C.unit = 1 := by
  ext i j
  simp only [rightMul, of_apply, Matrix.one_apply]
  rw [← laws.mul_unit i j]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Central elements are closed under addition. -/
theorem add_central {a b : Fin C.rdim → ℂ} (ha : C.IsCentral a) (hb : C.IsCentral b) :
    C.IsCentral (a + b) := by
  unfold IsCentral at *
  rw [leftMul_add, rightMul_add, ha, hb]

/-- Central elements are closed under scalar multiplication. -/
theorem smul_central (c : ℂ) {a : Fin C.rdim → ℂ} (ha : C.IsCentral a) : C.IsCentral (c • a) := by
  unfold IsCentral at *
  rw [leftMul_smul, rightMul_smul, ha]

/-- The unit is central. -/
theorem unit_central (laws : C.ReferenceLaws) : C.IsCentral C.unit := by
  unfold IsCentral
  rw [leftMul_unit_eq_one laws, rightMul_unit_eq_one laws]

/-- The star is additive. -/
theorem star_add (a b : Fin C.rdim → ℂ) : C.star (a + b) = C.star a + C.star b := by
  funext i
  simp only [star, leftMul_add, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib, Pi.add_apply]

/-- **The left multiplications by central elements.** -/
def centralAlg (laws : C.ReferenceLaws) : Subalgebra ℂ (Matrix (Fin C.rdim) (Fin C.rdim) ℂ) where
  carrier := {M | ∃ z, C.IsCentral z ∧ C.leftMul z = M}
  mul_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨C.prod z z', prod_central laws hz hz', leftMul_prod laws z z'⟩
  one_mem' := ⟨C.unit, unit_central laws, leftMul_unit_eq_one laws⟩
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨z + z', add_central hz hz', leftMul_add z z'⟩
  zero_mem' := ⟨0 • C.unit, smul_central 0 (unit_central laws), by
    rw [leftMul_smul, zero_smul]⟩
  algebraMap_mem' c := ⟨c • C.unit, smul_central c (unit_central laws), by
    rw [leftMul_smul, leftMul_unit_eq_one laws, Algebra.algebraMap_eq_smul_one]⟩

/-- Elements of the central algebra commute. -/
theorem centralAlg_comm (laws : C.ReferenceLaws) {M N : Matrix (Fin C.rdim) (Fin C.rdim) ℂ}
    (hM : M ∈ centralAlg laws) (hN : N ∈ centralAlg laws) : M * N = N * M := by
  obtain ⟨z, hz, rfl⟩ := hM
  obtain ⟨z', hz', rfl⟩ := hN
  rw [← leftMul_prod laws, ← leftMul_prod laws, (isCentral_iff_prod z).mp hz z']

/-- A proper subprojection has smaller rank. -/
theorem rank_lt_of_lt {n : Type} [Fintype n] [DecidableEq n] {E F : Matrix n n ℂ}
    (hEE : E * E = E) (hEF : E * F = F) (hFF : F * F = F) (hFE : F * E = F) (hne : F ≠ E) :
    F.rank < E.rank := by
  simp only [← Matrix.finrank_range_mulVecLin]
  apply Submodule.finrank_lt_finrank_of_lt
  rw [lt_iff_le_and_ne]
  constructor
  · rintro _ ⟨v, rfl⟩
    refine ⟨F *ᵥ v, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, hEF]
  · intro heq
    have hD : E - F ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    obtain ⟨v, hv⟩ : ∃ v, (E - F) *ᵥ v ≠ 0 := by
      by_contra h
      push Not at h
      apply hD
      ext i j
      have := congrFun (h (Pi.single j 1)) i
      simpa [mulVec, dotProduct, Pi.single_apply] using this
    have hw : (E - F) *ᵥ v ∈ LinearMap.range E.mulVecLin :=
      ⟨(E - F) *ᵥ v, by simp only [mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub, hEE, hEF]⟩
    rw [← heq] at hw
    obtain ⟨u, hu⟩ := hw
    simp only [mulVecLin_apply] at hu
    have h1 : F *ᵥ ((E - F) *ᵥ v) = (E - F) *ᵥ v := by rw [← hu, mulVec_mulVec, hFF]
    have h2 : F *ᵥ ((E - F) *ᵥ v) = 0 := by
      rw [mulVec_mulVec, Matrix.mul_sub, hFE, hFF, sub_self, zero_mulVec]
    exact hv (h1.symm.trans h2)

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
