module

public import SymPlGH.Core.Finite.FinitePowerDiagonals
public import SymPlGH.Core.ProjectiveFrame

/-!
# Projection criterion from binary channel readouts

A fixed nonzero row sum turns finite diagonal-readout rays into
finitely many matrices. One unchanged diagonal entry then fixes
the scale of the trace readouts. Their finite power traces force a
positive channel return to be a projection.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix ComplexOrder

/-- A fixed nonzero linear functional selects at most one point
of each ray. -/
theorem finite_of_projectiveRays_with_fixed_functional {K V : Type*}
    [Field K] [AddCommGroup V] [Module K V] (values : Set V)
    (finite : (projectiveRay K '' values).Finite) (read : V →ₗ[K] K)
    (value : K) (nonzero : value ≠ 0) (fixed : ∀ a ∈ values, read a = value) :
    values.Finite := by
  apply finite.of_finite_image
  intro a ha b hb ray
  obtain ⟨u, h⟩ := (projectiveRay_eq_iff K a b).mp ray
  have eq : (u : K) * value = value := by
    have law := congrArg read h
    simpa only [Units.smul_def, map_smul, smul_eq_mul, fixed a ha, fixed b hb] using law
  have one : (u : K) = 1 := mul_right_cancel₀ nonzero (eq.trans (one_mul value).symm)
  simpa only [Units.smul_def, one, one_smul] using h

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Paired diagonal entries of a map on matrix coordinates. -/
def channelDiagonalReadout (A : Matrix (I × I) (I × I) ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => A (j,j) (i,i)

/-- Diagonal coefficients of the full matrix-coordinate operator. -/
def channelTraceReadout (A : Matrix (I × I) (I × I) ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => A (i,j) (i,j)

/-- A fixed vector with nonzero coordinate forces a nonzero diagonal there. -/
theorem psd_diagonal_ne_zero_of_fixedVec
    {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℂ) (psd : A.PosSemidef) (i : J)
    (anchor : J → ℂ) (fixed : A *ᵥ anchor = anchor) (nonzero : anchor i ≠ 0) :
    A i i ≠ 0 := by
  intro zero
  let e : J → ℂ := Pi.single i 1
  have eStar : star e = e := by
    funext j
    by_cases h : j = i <;> simp [e, Pi.star_apply, h]
  have qf : star e ⬝ᵥ (A *ᵥ e) = 0 := by
    rw [eStar]
    simpa [e, Matrix.mulVec_single_one, Matrix.col_apply] using zero
  have column := psd.dotProduct_mulVec_zero_iff.mp qf
  have row (j : J) : A i j = 0 := by
    have eq : star (A j i) = A i j := congrArg (fun M : Matrix J J ℂ => M i j) psd.isHermitian
    have h := congrFun column j
    simp only [e, Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at h
    rw [h, star_zero] at eq
    exact eq.symm
  apply nonzero
  have v := congrFun fixed i
  simpa only [Matrix.mulVec, dotProduct, row, zero_mul, Finset.sum_const_zero] using v.symm

/-- The binary readout projection argument for a positive channel
return with an anchored fixed vector. The row sum and the two finite
rays premises can be supplied by a typed planar palette. -/
theorem psd_idempotent_of_finite_channel_readouts
    (A : Matrix (I × I) (I × I) ℂ) (psd : A.PosSemidef) (i : I)
    (anchor : I × I → ℂ) (fixed : A *ᵥ anchor = anchor) (nonzero : anchor (i,i) ≠ 0)
    (value : ℂ) (valueNe : value ≠ 0)
    (row : ∀ n : ℕ, ∑ j, channelDiagonalReadout (A ^ (n + 1)) i j = value)
    (diagonalRays : (projectiveRay ℂ '' Set.range
      (fun n : ℕ => channelDiagonalReadout (A ^ (n + 1)))).Finite)
    (traceRays : (projectiveRay ℂ '' Set.range
      (fun n : ℕ => channelTraceReadout (A ^ (n + 1)))).Finite) :
    IsIdempotentElem A := by
  let B (n : ℕ) := channelDiagonalReadout (A ^ (n + 1))
  let D (n : ℕ) := channelTraceReadout (A ^ (n + 1))
  let rowRead : Matrix I I ℂ →ₗ[ℂ] ℂ := ∑ j, Matrix.entryLinearMap ℂ ℂ i j
  have finB : (Set.range B).Finite := by
    apply finite_of_projectiveRays_with_fixed_functional _ diagonalRays rowRead value valueNe
    rintro _ ⟨n, rfl⟩
    simpa only [rowRead, LinearMap.sum_apply, Matrix.entryLinearMap_apply] using row n
  have diagValues : (Set.range (fun n : ℕ => (A ^ (n + 1)) (i,i) (i,i))).Finite := by
    apply (finB.image fun M => M i i).subset
    rintro _ ⟨n, rfl⟩
    exact ⟨B n, Set.mem_range_self n, rfl⟩
  have cap (n : ℕ) : D n i i = A (i,i) (i,i) :=
    psd_power_diagonal_eq_first_of_finite A psd (i,i) diagValues n
  have capNe : A (i,i) (i,i) ≠ 0 :=
    psd_diagonal_ne_zero_of_fixedVec A psd (i,i) anchor fixed nonzero
  have finD : (Set.range D).Finite := by
    apply finite_of_projectiveRays_with_fixed_functional _ traceRays
      (Matrix.entryLinearMap ℂ ℂ i i) _ capNe
    rintro _ ⟨n, rfl⟩
    exact cap n
  apply psd_idempotent_of_finite_power_traces A psd
  apply (finD.image fun M => ∑ i, ∑ j, M i j).subset
  rintro _ ⟨n, rfl⟩
  refine ⟨D n, Set.mem_range_self n, ?_⟩
  simp only [D, channelTraceReadout, Matrix.of_apply, Matrix.trace, Matrix.diag_apply,
    Fintype.sum_prod_type]

end SymPlGH
