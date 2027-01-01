module

public import SymPlGH.Core.GramComponentRowSumSpace

/-!
# Weighted Gram top projector

The top eigenspace is the span of the component gauge vectors.
Each vector is supported on a different component. The projector
uses one squared norm for each such vector.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core.GramComponentRowSumChart

open scoped Classical Matrix

variable {X I : Type} [Fintype X] {H : Matrix X X ℂ} (C : GramComponentRowSumChart H I)

/-- The points of a component. -/
def fibre (i : I) : Finset X :=
  Finset.univ.filter (fun x => C.component x = i)

/-- The energy of a component: the sum of the squared norms of the gauge over its points. -/
def energy (i : I) : ℝ :=
  ∑ y ∈ C.fibre i, ‖C.gauge y‖ ^ 2

/-- The energy of each component is positive. -/
theorem energy_pos (i : I) : 0 < C.energy i := by
  obtain ⟨x,hx⟩ := C.onto i
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,
    sq_pos_of_pos (norm_pos_iff.mpr (C.gaugeLive x))⟩

/-- The matrix of the orthogonal projection onto the top eigenspace. -/
def weightedTopProjection : Matrix X X ℂ := fun x y =>
  if C.component y = C.component x then
    C.gauge x * star (C.gauge y) / (C.energy (C.component x) : ℂ)
  else 0

private theorem gauge_square (x : X) : C.gauge x * star (C.gauge x) = ((‖C.gauge x‖ ^ 2 : ℝ) : ℂ) := by
  simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.mul_conj' (C.gauge x)

/-- The diagonal of the weighted top projection is the squared gauge over the energy. -/
theorem weightedTopProjection_diagonal (x : X) :
    C.weightedTopProjection x x = ((‖C.gauge x‖ ^ 2 / C.energy (C.component x) : ℝ) : ℂ) := by
  unfold weightedTopProjection
  rw [ite_eq_left rfl,C.gauge_square,Complex.ofReal_div]

/-- The diagonal entries of the weighted top projection are positive. -/
theorem weightedTopProjection_diagonal_pos (x : X) : 0 < (C.weightedTopProjection x x).re := by
  rw [C.weightedTopProjection_diagonal, Complex.ofReal_re]
  exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (C.gaugeLive x))) (C.energy_pos _)

/-- The weighted top projection sends `v` to the vector whose entry at `x` is `gauge x` times the
    sum of `conj (gauge y) * v y` over the fibre of the component of `x`, divided by the energy of
    that component. -/
theorem weightedTopProjection_apply_vec (v : X → ℂ) (x : X) :
    C.weightedTopProjection.mulVec v x =
      C.gauge x * ((∑ y ∈ C.fibre (C.component x), star (C.gauge y) * v y) /
        (C.energy (C.component x) : ℂ)) := by
  change (∑ y, (if C.component y = C.component x then
    C.gauge x * star (C.gauge y) / (C.energy (C.component x) : ℂ) else 0) * v y) = _
  rw [div_eq_mul_inv,mul_comm _ ((C.energy (C.component x) : ℂ)⁻¹),← mul_assoc,Finset.mul_sum]
  rw [fibre,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases same : C.component y = C.component x
  · simp only [ite_eq_left same]
    ring
  · simp [same]

/-- The weighted top projection fixes every eigenvector at the cap value. -/
theorem weightedTopProjection_eq_self_of_atCap (v : X → ℂ)
    (eigen : H.mulVec v = (C.cap : ℂ) • v) :
    C.weightedTopProjection.mulVec v = v := by
  have constant := (C.atCap_iff v).mp eigen
  funext x
  let scale := (C.gauge x)⁻¹ * v x
  let S := C.fibre (C.component x)
  let normSq (y : X) := ((‖C.gauge y‖ ^ 2 : ℝ) : ℂ)
  have read (y : X) (hy : y ∈ S) : v y = C.gauge y * scale := by
    have h := constant y x (Finset.mem_filter.mp hy).2
    change (C.gauge y)⁻¹ * v y = scale at h
    rw [← h, ← mul_assoc,mul_inv_cancel₀ (C.gaugeLive y),one_mul]
  have sumEq : (∑ y ∈ S, star (C.gauge y) * v y) =
      (∑ y ∈ S, normSq y) * scale := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y hy
    rw [read y hy, ← mul_assoc, mul_comm (star (C.gauge y)), C.gauge_square]
  have normSum : (∑ y ∈ S, normSq y) = (C.energy (C.component x) : ℂ) :=
    (Complex.ofReal_sum _ _).symm
  rw [C.weightedTopProjection_apply_vec]
  change C.gauge x * ((∑ y ∈ S, star (C.gauge y) * v y) / (C.energy (C.component x) : ℂ)) = _
  rw [sumEq, normSum, mul_comm _ scale, mul_div_cancel_right₀, ← mul_assoc,
    mul_inv_cancel₀ (C.gaugeLive x), one_mul]
  exact Complex.ofReal_ne_zero.mpr (C.energy_pos _).ne'

/-- The range of the weighted top projection consists of eigenvectors at the cap. -/
theorem weightedTopProjection_range_atCap (v : X → ℂ) :
    H.mulVec (C.weightedTopProjection.mulVec v) =
      (C.cap : ℂ) • C.weightedTopProjection.mulVec v := by
  apply (C.atCap_iff _).mpr
  intro x y same
  rw [C.weightedTopProjection_apply_vec,C.weightedTopProjection_apply_vec,
    ← mul_assoc,← mul_assoc,inv_mul_cancel₀ (C.gaugeLive x),inv_mul_cancel₀ (C.gaugeLive y),
    one_mul,one_mul,same]

/-- The weighted top projection is idempotent. -/
theorem weightedTopProjection_idempotent :
    C.weightedTopProjection * C.weightedTopProjection = C.weightedTopProjection := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec]
  exact C.weightedTopProjection_eq_self_of_atCap _ (C.weightedTopProjection_range_atCap v)

/-- The weighted top projection is self-adjoint. -/
theorem weightedTopProjection_adjoint : C.weightedTopProjectionᴴ = C.weightedTopProjection := by
  ext x y
  change star (if C.component x = C.component y then
    C.gauge y * star (C.gauge x) / (C.energy (C.component y) : ℂ) else 0) =
      if C.component y = C.component x then
        C.gauge x * star (C.gauge y) / (C.energy (C.component x) : ℂ) else 0
  by_cases same : C.component x = C.component y
  · rw [ite_eq_left same,ite_eq_left same.symm,star_div₀,star_mul,star_star,mul_comm]
    simp only [Complex.star_def, Complex.conj_ofReal, same]
  · rw [ite_eq_right same,ite_eq_right (Ne.symm same),star_zero]

/-- The weighted top projection is the unique self-adjoint matrix with range in the top eigenspace
    that fixes it. -/
theorem weightedTopProjection_unique (P : Matrix X X ℂ) (adjoint : Pᴴ = P)
    (range : ∀ v, H.mulVec (P.mulVec v) = (C.cap : ℂ) • P.mulVec v)
    (fix : ∀ v, H.mulVec v = (C.cap : ℂ) • v → P.mulVec v = v) :
    P = C.weightedTopProjection := by
  have left : C.weightedTopProjection * P = P := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec]
    exact C.weightedTopProjection_eq_self_of_atCap _ (range v)
  have right : P * C.weightedTopProjection = C.weightedTopProjection := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec]
    exact fix _ (C.weightedTopProjection_range_atCap v)
  have flipped := congrArg Matrix.conjTranspose left
  rw [Matrix.conjTranspose_mul, adjoint, C.weightedTopProjection_adjoint] at flipped
  exact flipped.symm.trans right

end SymPlGH.Core.GramComponentRowSumChart
