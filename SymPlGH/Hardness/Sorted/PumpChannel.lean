module

public import SymPlGH.Hardness.Sorted.PumpAverage
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import SymPlGH.Core.AffinePolynomialClosure

/-!
# The annular channel `Φ` and its fixed-space projection `Π`

See Section 28. `K` is a complex Hadamard matrix of order `q`
with unimodular entries (Mathlib's `Matrix.IsHadamard`: `K K* = q I`). For
columns `c, d` put `w_cd(r) = K(r,c) conj K(r,d)`,
`L_cd = w_cd w_cd^* / q` and
`Φ(X) = q⁻¹ ∑_{c,d} L_cd X L_cd`.

* `l_mul_L`, `sum_L`, `l_conjTranspose`: for fixed `c` the `L_cd` are the
  orthogonal projections onto an orthogonal basis (at fixed `c` the
  normalized vectors are orthonormal and span).
* `channel`: `Φ` is the average of the `q` pinchings
  `X ↦ ∑_d L_cd X L_cd`, each a Hilbert–Schmidt orthogonal projection
  (a `ProjectionAverage` on `EuclideanSpace ℂ (ι × ι)`); so the results
  of `PumpAverage` apply: spectrum in `[0,1]`, the fixed space is the set
  of matrices diagonal in every ratio basis, `Φ^j → Π`, membership of
  `Π X` in every closed set containing all `Φ^j X`, and the exact
  stacking interpolation.
* `phi_apply`: the entries of `Φ` as a map from `ss'` to `rr'`,
  `q⁻³ |∑_c K(r,c) conj K(s,c) K(s',c) conj K(r',c)|²`. This is the value
  of the plane annulus of Section 28 (four two-edge paths between two
  column vertices through the rows `r, r', s', s`, with opposite signs at
  each row), see `annulus_eq`.
* `phi_nonneg`, `phi_diag`, `phi_rowSum`, `phi_trace`, `phi_posSemidef`:
  `Φ` preserves entrywise nonnegativity, positive semidefiniteness and
  trace, its output has diagonal `tr X / q` and constant row sum
  `1* X 1 / q`.
* `piMat` (`Π` on matrices) with `piMat_tendsto`, `phi_piMat`,
  `pinch_piMat`, `piMat_mulVec_w` (every `w_cd` is an eigenvector of
  `Π X`: `Π X` is diagonal in every ratio basis), and the preserved
  quantities `piMat_trace`, `piMat_diag`, `piMat_rowSum`, `piMat_sum`,
  `piMat_nonneg`, `piMat_posSemidef`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

/-! The Hadamard hypothesis is Mathlib's `Matrix.IsHadamard` (unitary
entries, `K K* = K* K = q I`, for `K` of order
`q`). The lemmas below are the forms used here. -/

namespace Matrix.IsHadamard

open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}

variable (hK : K.IsHadamard)
include hK

/-- Every entry of `K` has unit modulus. -/
theorem _root_.SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular (r c : ι) : conj (K r c) * K r c = 1 := by
  have := (Unitary.mem_iff.mp (hK.apply_mem r c)).1
  simpa [RCLike.star_def] using this

/-- Every entry of `K` has unit modulus, in the form `z · conj z = 1`. -/
theorem _root_.SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular' (r c : ι) : K r c * conj (K r c) = 1 := by
  rw [mul_comm]; exact (SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular (hK := hK)) r c

/-- The order of `K` is nonzero. -/
theorem _root_.SymPlGH.Hardness.Sorted.IsHadamard.cardC_ne_zero [Nonempty ι] : (Fintype.card ι : ℂ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α := ι)).ne'

/-- Orthogonality of rows: `∑_c K(r,c) conj K(r',c) = q [r = r']`. -/
theorem _root_.SymPlGH.Hardness.Sorted.IsHadamard.row_orth (r r' : ι) :
    ∑ c, K r c * conj (K r' c) = if r = r' then (Fintype.card ι : ℂ) else 0 := by
  have := congrFun (congrFun hK.mul_conjTranspose r) r'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  simpa [RCLike.star_def] using this

/-- Orthogonality of columns: `∑_r conj K(r,d) K(r,d') = q [d = d']`. -/
theorem _root_.SymPlGH.Hardness.Sorted.IsHadamard.col_orth [Nonempty ι] (d d' : ι) :
    ∑ r, conj (K r d) * K r d' = if d = d' then (Fintype.card ι : ℂ) else 0 := by
  have := congrFun (congrFun hK.conjTranspose_mul d) d'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  simpa [RCLike.star_def] using this

/-- The columns of `K` are orthogonal with squared norm `q`. -/
theorem _root_.SymPlGH.Hardness.Sorted.IsHadamard.col_orth' [Nonempty ι] (d d' : ι) :
    ∑ r, K r d * conj (K r d') = if d = d' then (Fintype.card ι : ℂ) else 0 := by
  have := congrArg conj ((SymPlGH.Hardness.Sorted.IsHadamard.col_orth (hK := hK)) d d')
  simp only [map_sum, map_mul, Complex.conj_conj] at this
  rw [this]
  split_ifs <;> simp

end Matrix.IsHadamard

namespace SymPlGH.Hardness.Sorted.Channel

open Matrix Finset
open scoped ComplexConjugate ComplexOrder InnerProductSpace BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}

/-- The ratio vector `w_cd(r) = K(r,c) conj K(r,d)`. -/
def w (K : Matrix ι ι ℂ) (c d : ι) (r : ι) : ℂ := K r c * conj (K r d)

/-- The rank-one projection `L_cd = w_cd w_cd^* / q`. -/
def L (K : Matrix ι ι ℂ) (c d : ι) : Matrix ι ι ℂ :=
  Matrix.of fun r r' => (Fintype.card ι : ℂ)⁻¹ * (w K c d r * conj (w K c d r'))

/-- The pinching in the ratio basis of the column `c`. -/
def pinch (K : Matrix ι ι ℂ) (c : ι) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ d, L K c d * X * L K c d

/-- **The annular channel** `Φ(X) = q⁻¹ ∑_{c,d} L_cd X L_cd` (Section 28). -/
def phi (K : Matrix ι ι ℂ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Fintype.card ι : ℂ)⁻¹ • ∑ c, pinch K c X

/-- Each pinching projection is self-adjoint. -/
theorem l_conjTranspose (c d : ι) : (L K c d)ᴴ = L K c d := by
  ext r r'
  simp [L, Matrix.conjTranspose_apply, RCLike.star_def, mul_comm]

/-- The pairing of ratio vectors of one column: `⟨w_cd, w_cd'⟩ = q [d = d']`. -/
theorem w_inner (hK : K.IsHadamard) [Nonempty ι] (c d d' : ι) :
    ∑ r, conj (w K c d r) * w K c d' r = if d = d' then (Fintype.card ι : ℂ) else 0 := by
  rw [← (SymPlGH.Hardness.Sorted.IsHadamard.col_orth' (hK := hK)) d d']
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [w, map_mul, Complex.conj_conj]
  have := (SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular (hK := hK)) r c
  linear_combination (K r d * conj (K r d')) * this

/-- The pinching projections of one column are orthogonal idempotents. -/
theorem l_mul_L (hK : K.IsHadamard) [Nonempty ι] (c d d' : ι) :
    L K c d * L K c d' = if d = d' then L K c d else 0 := by
  have hq := (SymPlGH.Hardness.Sorted.IsHadamard.cardC_ne_zero (hK := hK))
  ext r r''
  simp only [L, Matrix.mul_apply, Matrix.of_apply]
  have key : ∑ r', (Fintype.card ι : ℂ)⁻¹ * (w K c d r * conj (w K c d r')) *
      ((Fintype.card ι : ℂ)⁻¹ * (w K c d' r' * conj (w K c d' r''))) =
      (Fintype.card ι : ℂ)⁻¹ * (Fintype.card ι : ℂ)⁻¹ * w K c d r * conj (w K c d' r'') *
        ∑ r', conj (w K c d r') * w K c d' r' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    ring
  rw [key, w_inner hK]
  split_ifs with h
  · subst h; simp only [Matrix.of_apply]; field_simp
  · simp

/-- Each row of the pinching weights sums to one. -/
theorem sum_L (hK : K.IsHadamard) (c : ι) : ∑ d, L K c d = 1 := by
  ext r r'
  simp only [L, Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply]
  have e : ∑ d, (Fintype.card ι : ℂ)⁻¹ * (w K c d r * conj (w K c d r')) =
      (Fintype.card ι : ℂ)⁻¹ * (K r c * conj (K r' c)) * ∑ d, K r' d * conj (K r d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [w, map_mul, Complex.conj_conj]
    ring
  rw [e, (SymPlGH.Hardness.Sorted.IsHadamard.row_orth (hK := hK))]
  by_cases h : r = r'
  · subst h
    have : Nonempty ι := ⟨r⟩
    simp only [↓reduceIte]
    rw [(SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular' (hK := hK))]
    field_simp [(SymPlGH.Hardness.Sorted.IsHadamard.cardC_ne_zero (hK := hK))]
  · simp [h, Ne.symm h]

/-- Each pinching is idempotent. -/
theorem pinch_pinch (hK : K.IsHadamard) [Nonempty ι] (c : ι) (X : Matrix ι ι ℂ) :
    pinch K c (pinch K c X) = pinch K c X := by
  unfold pinch
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single d]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, l_mul_L hK, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, l_mul_L hK]
    simp only [↓reduceIte]
  · intro d' _ hd'
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, l_mul_L hK]
    simp [hd']
  · simp

/-- The Hilbert–Schmidt pairing `∑ conj X Y`. -/
def hs (X Y : Matrix ι ι ℂ) : ℂ := ∑ r, ∑ r', conj (X r r') * Y r r'

/-- The Hilbert–Schmidt product is `tr(Xᴴ Y)`. -/
theorem hs_eq_trace (X Y : Matrix ι ι ℂ) : hs X Y = (Xᴴ * Y).trace := by
  simp only [hs, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def]
  rw [Finset.sum_comm]

/-- Each pinching is symmetric for the Hilbert–Schmidt product. -/
theorem hs_pinch (c : ι) (X Y : Matrix ι ι ℂ) : hs (pinch K c X) Y = hs X (pinch K c Y) := by
  rw [hs_eq_trace, hs_eq_trace]
  unfold pinch
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, l_conjTranspose]
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-! ### Transport to a Euclidean space -/

/-- Matrices as vectors of `EuclideanSpace ℂ (ι × ι)`. -/
def vec : Matrix ι ι ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (ι × ι) where
  toFun X := WithLp.toLp 2 fun p => X p.1 p.2
  invFun v := Matrix.of fun r r' => v (r, r')
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Vectorization carries the Hilbert–Schmidt product to the inner product. -/
theorem inner_vec (X Y : Matrix ι ι ℂ) : ⟪vec X, vec Y⟫_ℂ = hs X Y := by
  rw [PiLp.inner_apply, hs, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
  rw [RCLike.inner_apply']
  rfl

/-- The pinching as a linear map. -/
def pinchLin (K : Matrix ι ι ℂ) (c : ι) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := pinch K c
  map_add' X Y := by simp [pinch, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' a X := by simp [pinch, Finset.smul_sum]

/-- **The channel as an average of projections** (Section 28). -/
def channel (hK : K.IsHadamard) [Nonempty ι] :
    ProjectionAverage ι (EuclideanSpace ℂ (ι × ι)) where
  P c := vec.toLinearMap ∘ₗ pinchLin K c ∘ₗ vec.symm.toLinearMap
  symm c x y := by
    obtain ⟨X, rfl⟩ := vec.surjective x
    obtain ⟨Y, rfl⟩ := vec.surjective y
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    rw [inner_vec, inner_vec]
    exact hs_pinch c X Y
  idem c x := by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    exact congrArg vec (pinch_pinch hK c _)

section Free

variable [Nonempty ι]

/-- Unvectorization is continuous. -/
theorem vec_continuous : Continuous (vec.symm : EuclideanSpace ℂ (ι × ι) → Matrix ι ι ℂ) :=
  LinearMap.continuous_of_finiteDimensional vec.symm.toLinearMap

/-- Each pinching projection is the rank-one projection onto its ratio vector. -/
theorem l_mulVec (c d : ι) (v : ι → ℂ) :
    L K c d *ᵥ v = ((Fintype.card ι : ℂ)⁻¹ * ∑ r, conj (w K c d r) * v r) • w K c d := by
  ext r
  simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r' _ => ?_
  ring

/-- **The annulus value** of Section 28: two column vertices `c, d`, four
two-edge paths between them through the rows `r, r', s', s` in cyclic
order, each row joined to the two columns by edges of opposite signs. -/
def annulus (K : Matrix ι ι ℂ) (r r' s s' : ι) : ℂ :=
  ∑ c, ∑ d, w K c d r * conj (w K c d s) * w K c d s' * conj (w K c d r')

/-- The annulus is `|∑_c K(r,c) conj K(s,c) K(s',c) conj K(r',c)|²`. -/
theorem annulus_eq (r r' s s' : ι) :
    annulus K r r' s s' =
      (Complex.normSq (∑ c, K r c * conj (K s c) * K s' c * conj (K r' c)) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self, mul_comm, map_sum, Finset.sum_mul, annulus]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [w, map_mul, Complex.conj_conj]
  ring

/-- A fourfold sum may be taken with the last two indices outermost. -/
theorem sum4 (f : ι → ι → ι → ι → ℂ) :
    ∑ c, ∑ d, ∑ s', ∑ s, f c d s s' = ∑ s, ∑ s', ∑ c, ∑ d, f c d s s' := by
  calc ∑ c, ∑ d, ∑ s', ∑ s, f c d s s' = ∑ c, ∑ d, ∑ s, ∑ s', f c d s s' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ s, ∑ d, ∑ s', f c d s s' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ c, ∑ d, ∑ s', f c d s s' := Finset.sum_comm
    _ = ∑ s, ∑ c, ∑ s', ∑ d, f c d s s' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ s', ∑ c, ∑ d, f c d s s' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The channel `Φ` is `q⁻³` times the annulus sum. -/
theorem phi_apply (X : Matrix ι ι ℂ) (r r' : ι) :
    phi K X r r' = (Fintype.card ι : ℂ)⁻¹ ^ 3 * ∑ s, ∑ s', annulus K r r' s s' * X s s' := by
  have hL : ∀ c d, (L K c d * X * L K c d) r r' =
      ∑ s', ∑ s, L K c d r s * X s s' * L K c d s' r' := by
    intro c d
    simp only [Matrix.mul_apply, Finset.sum_mul]
  calc phi K X r r' = ∑ c, ∑ d, ∑ s', ∑ s,
        (Fintype.card ι : ℂ)⁻¹ * (L K c d r s * X s s' * L K c d s' r') := by
        simp only [phi, pinch, Matrix.smul_apply, Matrix.sum_apply, hL, smul_eq_mul,
          Finset.mul_sum]
    _ = ∑ s, ∑ s', ∑ c, ∑ d,
        (Fintype.card ι : ℂ)⁻¹ * (L K c d r s * X s s' * L K c d s' r') := sum4 _
    _ = _ := by
        simp only [annulus, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        simp only [L, Matrix.of_apply]
        ring

/-- **Entrywise nonnegativity is preserved** (Lemma 28.2). -/
theorem phi_nonneg {X : Matrix ι ι ℂ} (hX : ∀ s s', 0 ≤ X s s') (r r' : ι) : 0 ≤ phi K X r r' := by
  rw [phi_apply]
  refine mul_nonneg (pow_nonneg (inv_nonneg.mpr (by exact_mod_cast Nat.zero_le _)) _)
    (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun s' _ => mul_nonneg ?_ (hX s s'))
  rw [annulus_eq]
  exact_mod_cast Complex.normSq_nonneg _

/-- **Positive semidefiniteness is preserved** (Lemma 28.2). -/
theorem phi_posSemidef {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : (phi K X).PosSemidef := by
  unfold phi pinch
  refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr (by exact_mod_cast Nat.zero_le _))
  refine Matrix.posSemidef_sum _ fun c _ => Matrix.posSemidef_sum _ fun d _ => ?_
  have := hX.conjTranspose_mul_mul_same (L K c d)
  rwa [l_conjTranspose] at this

/-- The iterates of `Φ` preserve nonnegativity. -/
theorem phi_iterate_nonneg {X : Matrix ι ι ℂ} (hX : ∀ s s', 0 ≤ X s s') (j : ℕ) :
    ∀ s s', 0 ≤ (phi K)^[j] X s s' := by
  induction j generalizing X with
  | zero => exact hX
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih (phi_nonneg hX)

/-- The iterates of `Φ` preserve positive semidefiniteness. -/
theorem phi_iterate_posSemidef {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (j : ℕ) :
    ((phi K)^[j] X).PosSemidef := by
  induction j generalizing X with
  | zero => exact hX
  | succ j ih => rw [Function.iterate_succ_apply]; exact ih (phi_posSemidef hX)

/-- The positive semidefinite matrices form a closed set. -/
theorem isClosed_posSemidef : IsClosed {Y : Matrix ι ι ℂ | Y.PosSemidef} := by
  have e : {Y : Matrix ι ι ℂ | Y.PosSemidef} =
      {Y | Yᴴ = Y} ∩ ⋂ x : ι → ℂ, {Y | 0 ≤ star x ⬝ᵥ (Y *ᵥ x)} := by
    ext Y
    simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [e]
  refine IsClosed.inter (isClosed_eq (by fun_prop) continuous_id) (isClosed_iInter fun x => ?_)
  refine isClosed_le continuous_const ?_
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

end Free

variable (hK : K.IsHadamard) [Nonempty ι]
include hK

/-- The averaged operator of the channel is `Φ` under vectorization. -/
theorem channel_op (X : Matrix ι ι ℂ) : (channel hK).op (vec X) = vec (phi K X) := by
  rw [ProjectionAverage.op_apply]
  simp only [channel, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    LinearEquiv.symm_apply_apply, phi, map_smul, map_sum]
  rfl

/-- The powers of the averaged operator are the iterates of `Φ` under vectorization. -/
theorem channel_op_pow (j : ℕ) (X : Matrix ι ι ℂ) :
    ((channel hK).op ^ j) (vec X) = vec ((phi K)^[j] X) := by
  induction j generalizing X with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, channel_op, ih, Function.iterate_succ_apply]

/-- **The limit `Π`** on matrices (Section 28). -/
def piMat (X : Matrix ι ι ℂ) : Matrix ι ι ℂ := vec.symm ((channel hK).proj (vec X))

/-- `Φ^j X → Π X`. -/
theorem piMat_tendsto (X : Matrix ι ι ℂ) :
    Filter.Tendsto (fun j => (phi K)^[j] X) Filter.atTop (nhds (piMat hK X)) := by
  have := ((vec_continuous).tendsto _).comp ((channel hK).tendsto_pow (vec X))
  simp only [Function.comp_def, channel_op_pow, LinearEquiv.symm_apply_apply] at this
  exact this

/-- **Membership by convergence** (for Lemma 28.3): a closed set of matrices
containing every `Φ^j X`, `j ≥ 1`, contains `Π X`. -/
theorem piMat_mem_of_closed {S : Set (Matrix ι ι ℂ)} (hS : IsClosed S) (X : Matrix ι ι ℂ)
    (h : ∀ j, 1 ≤ j → (phi K)^[j] X ∈ S) : piMat hK X ∈ S :=
  hS.mem_of_tendsto (piMat_tendsto hK X) (Filter.eventually_atTop.mpr ⟨1, h⟩)

/-- The channel fixes the image of its fixed-space projection. -/
theorem phi_piMat (X : Matrix ι ι ℂ) : phi K (piMat hK X) = piMat hK X := by
  apply vec.injective
  rw [← channel_op, piMat, LinearEquiv.apply_symm_apply, ProjectionAverage.op_proj]

/-- `Π X` is fixed by every pinching: it is diagonal in every ratio
basis. -/
theorem pinch_piMat (c : ι) (X : Matrix ι ι ℂ) : pinch K c (piMat hK X) = piMat hK X := by
  have := (channel hK).p_proj c (vec X)
  simp only [channel, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply] at this
  have h2 := congrArg vec.symm this
  simp only [LinearEquiv.symm_apply_apply] at h2
  exact h2

/-- The pinching projection at `d'` fixes the ratio vector of `d` when `d' = d` and kills it
    otherwise. -/
theorem l_mulVec_w (c d d' : ι) :
    L K c d' *ᵥ w K c d = if d' = d then w K c d else 0 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply]
  have e : ∑ r', (Fintype.card ι : ℂ)⁻¹ * (w K c d' r * conj (w K c d' r')) * w K c d r' =
      (Fintype.card ι : ℂ)⁻¹ * w K c d' r * ∑ r', conj (w K c d' r') * w K c d r' := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ => ?_; ring
  rw [e, w_inner hK]
  split_ifs with h
  · subst h; field_simp [(SymPlGH.Hardness.Sorted.IsHadamard.cardC_ne_zero (hK := hK))]
  · simp

/-- **Every ratio vector is an eigenvector of `Π X`** (Lemma 28.3: the fixed
space consists of the matrices diagonal in every one of these bases). -/
theorem piMat_mulVec_w (X : Matrix ι ι ℂ) (c d : ι) :
    ∃ μ : ℂ, piMat hK X *ᵥ w K c d = μ • w K c d := by
  have hfix := pinch_piMat hK c X
  refine ⟨(Fintype.card ι : ℂ)⁻¹ * ∑ r, conj (w K c d r) * (piMat hK X *ᵥ w K c d) r, ?_⟩
  conv_lhs => rw [← hfix]
  unfold pinch
  rw [Matrix.sum_mulVec]
  rw [Finset.sum_eq_single d]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, l_mulVec_w hK c d d]
    simp only [↓reduceIte]
    rw [l_mulVec]
  · intro d' _ hd'
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, l_mulVec_w hK c d d']
    simp only [hd', ↓reduceIte, Matrix.mulVec_zero]
  · simp


/-! ### Entries: the plane annulus -/

/-- The annulus on the diagonal is `q ^ 2` on equal arguments and zero otherwise. -/
theorem annulus_diag (r s s' : ι) :
    annulus K r r s s' = if s = s' then (Fintype.card ι : ℂ) ^ 2 else 0 := by
  rw [annulus_eq]
  have e : ∑ c, K r c * conj (K s c) * K s' c * conj (K r c) = ∑ c, K s' c * conj (K s c) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    have := (SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular' (hK := hK)) r c
    linear_combination (conj (K s c) * K s' c) * this
  rw [e, (SymPlGH.Hardness.Sorted.IsHadamard.row_orth (hK := hK))]
  by_cases h : s = s'
  · subst h; simp; ring
  · simp [h, Ne.symm h]

/-- Every row sum of the annulus is `q ^ 2`. -/
theorem annulus_rowSum (r s s' : ι) :
    ∑ r', annulus K r r' s s' = (Fintype.card ι : ℂ) ^ 2 := by
  simp only [annulus]
  rw [Finset.sum_comm]
  have e : ∀ c, ∑ r', ∑ d, w K c d r * conj (w K c d s) * w K c d s' * conj (w K c d r') =
      (Fintype.card ι : ℂ) := by
    intro c
    rw [Finset.sum_comm]
    have : ∀ d, ∑ r', w K c d r * conj (w K c d s) * w K c d s' * conj (w K c d r') =
        w K c d r * conj (w K c d s) * w K c d s' * ∑ r', conj (K r' c) * K r' d := by
      intro d
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ => ?_
      simp only [w, map_mul, Complex.conj_conj]
    simp_rw [this, (SymPlGH.Hardness.Sorted.IsHadamard.col_orth (hK := hK))]
    rw [Finset.sum_eq_single c (fun d _ hd => by simp [Ne.symm hd]) (by simp)]
    simp only [↓reduceIte, w]
    rw [(SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular' (hK := hK)) r c, (SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular' (hK := hK)) s c, (SymPlGH.Hardness.Sorted.IsHadamard.entry_unimodular' (hK := hK)) s' c]
    simp
  simp_rw [e]
  simp [sq]

/-- **The output diagonal is `tr X / q`** (Lemma 28.2). -/
theorem phi_diag (X : Matrix ι ι ℂ) (r : ι) :
    phi K X r r = (Fintype.card ι : ℂ)⁻¹ * X.trace := by
  rw [phi_apply]
  simp only [annulus_diag hK, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.mul_sum, Matrix.trace]
  simp only [Matrix.diag]
  have hq := (SymPlGH.Hardness.Sorted.IsHadamard.cardC_ne_zero (hK := hK))
  field_simp

/-- **Constant row sum `1* X 1 / q`** (Lemma 28.2). -/
theorem phi_rowSum (X : Matrix ι ι ℂ) (r : ι) :
    ∑ r', phi K X r r' = (Fintype.card ι : ℂ)⁻¹ * ∑ s, ∑ s', X s s' := by
  rw [Finset.sum_congr rfl fun r' _ => phi_apply X r r']
  rw [← Finset.mul_sum, Finset.sum_comm]
  have : ∀ s, ∑ r', ∑ s', annulus K r r' s s' * X s s' =
      (Fintype.card ι : ℂ) ^ 2 * ∑ s', X s s' := by
    intro s
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← Finset.sum_mul, annulus_rowSum hK]
  simp_rw [this, ← Finset.mul_sum]
  have hq := (SymPlGH.Hardness.Sorted.IsHadamard.cardC_ne_zero (hK := hK))
  field_simp

/-- **The trace is preserved** (Lemma 28.2). -/
theorem phi_trace (X : Matrix ι ι ℂ) : (phi K X).trace = X.trace := by
  have e : (phi K X).trace = ∑ _r : ι, (Fintype.card ι : ℂ)⁻¹ * X.trace := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_congr rfl fun r _ => phi_diag hK X r
  rw [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (SymPlGH.Hardness.Sorted.IsHadamard.cardC_ne_zero (hK := hK)), one_mul]

/-- The sum of all entries is preserved. -/
theorem phi_sum (X : Matrix ι ι ℂ) : ∑ r, ∑ r', phi K X r r' = ∑ s, ∑ s', X s s' := by
  simp_rw [phi_rowSum hK]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (SymPlGH.Hardness.Sorted.IsHadamard.cardC_ne_zero (hK := hK)), one_mul]

/-! ### Quantities preserved by `Π` -/

/-- The iterates of `Φ` preserve the trace. -/
theorem phi_iterate_trace (X : Matrix ι ι ℂ) (j : ℕ) : ((phi K)^[j] X).trace = X.trace := by
  induction j generalizing X with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, ih, phi_trace hK]

/-- The iterates of `Φ` preserve the sum of all entries. -/
theorem phi_iterate_sum (X : Matrix ι ι ℂ) (j : ℕ) :
    ∑ r, ∑ r', (phi K)^[j] X r r' = ∑ s, ∑ s', X s s' := by
  induction j generalizing X with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, ih, phi_sum hK]

/-- The fixed-space projection preserves the trace. -/
theorem piMat_trace (X : Matrix ι ι ℂ) : (piMat hK X).trace = X.trace :=
  piMat_mem_of_closed hK (S := {Y | Y.trace = X.trace})
    (isClosed_eq (by unfold Matrix.trace Matrix.diag; fun_prop) continuous_const) X
    (fun j _ => phi_iterate_trace hK X j)

/-- The fixed-space projection preserves the sum of all entries. -/
theorem piMat_sum (X : Matrix ι ι ℂ) :
    ∑ r, ∑ r', piMat hK X r r' = ∑ s, ∑ s', X s s' :=
  piMat_mem_of_closed hK (S := {Y | ∑ r, ∑ r', Y r r' = ∑ s, ∑ s', X s s'})
    (isClosed_eq (by fun_prop) continuous_const) X (fun j _ => phi_iterate_sum hK X j)

/-- The fixed-space projection of a nonnegative matrix is nonnegative. -/
theorem piMat_nonneg {X : Matrix ι ι ℂ} (hX : ∀ s s', 0 ≤ X s s') (r r' : ι) :
    0 ≤ piMat hK X r r' := by
  have : piMat hK X ∈ {Y : Matrix ι ι ℂ | ∀ s s', 0 ≤ Y s s'} := by
    refine piMat_mem_of_closed hK ?_ X (fun j _ => phi_iterate_nonneg hX j)
    have e : {Y : Matrix ι ι ℂ | ∀ s s', 0 ≤ Y s s'} = ⋂ s, ⋂ s', {Y | 0 ≤ Y s s'} := by
      ext Y; simp
    rw [e]
    exact isClosed_iInter fun s => isClosed_iInter fun s' =>
      isClosed_le continuous_const (by fun_prop)
  exact this r r'

/-- The fixed-space projection of a positive semidefinite matrix is positive semidefinite. -/
theorem piMat_posSemidef {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : (piMat hK X).PosSemidef :=
  piMat_mem_of_closed hK isClosed_posSemidef X (fun j _ => phi_iterate_posSemidef hX j)

/-- The diagonal of `Π X` is `tr X / q`. -/
theorem piMat_diag (X : Matrix ι ι ℂ) (r : ι) :
    piMat hK X r r = (Fintype.card ι : ℂ)⁻¹ * X.trace := by
  rw [← phi_piMat hK X, phi_diag hK, piMat_trace]

/-- The row sums of `Π X` are `1* X 1 / q`. -/
theorem piMat_rowSum (X : Matrix ι ι ℂ) (r : ι) :
    ∑ r', piMat hK X r r' = (Fintype.card ι : ℂ)⁻¹ * ∑ s, ∑ s', X s s' := by
  rw [← phi_piMat hK X, phi_rowSum hK, piMat_sum]

/-- **Exact stacking interpolation on matrices** (Lemma 28.4: for `M`
insertions every occurrence is replaced by the same power `Φ^j`, `j ≥ 1`,
and Vandermonde interpolation at successive positive integers recovers
the coefficient at `1`, the desired value). The coefficients `γ` depend
only on `K` and on the number `M` of occurrences. -/
theorem piMat_stacking (M : ℕ) :
    ∃ (N : ℕ) (γ : Fin N → ℂ), ∀ (F : MultilinearMap (RingHom.id ℂ) (fun _ : Fin M => Matrix ι ι ℂ) ℂ)
      (X : Fin M → Matrix ι ι ℂ),
      F (fun k => piMat hK (X k)) =
        ∑ j : Fin N, γ j * F (fun k => (phi K)^[j.val + 1] (X k)) := by
  obtain ⟨N, γ, hγ⟩ := (channel hK).stacking M
  refine ⟨N, γ, fun F X => ?_⟩
  have := hγ (F.compLinearMap fun _ => vec.symm.toLinearMap) (fun k => vec (X k))
  simp only [MultilinearMap.compLinearMap_apply, LinearEquiv.coe_toLinearMap, channel_op_pow,
    LinearEquiv.symm_apply_apply] at this
  exact this

omit hK [Nonempty ι] in
/-- Zariski closed sets are closed. -/
theorem isClosed_polynomialClosure {κ : Type*} (A : Set (κ → ℂ)) :
    IsClosed (SymPlGH.polynomialClosure A) := by
  have e : SymPlGH.polynomialClosure A =
      ⋂ p ∈ SymPlGH.vanishingPolynomials A, {x | MvPolynomial.eval x p = 0} := by
    ext x; simp [SymPlGH.polynomialClosure]
  rw [e]
  exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

/-- **Conic membership by convergence** (Lemma 28.4: it belongs to the
Zariski closure by ordinary convergence): if every `Φ^j X`, `j ≥ 1`, lies
in the polynomial closure of `A` (as a table on `ι × ι`), so does
`Π X`. -/
theorem piMat_mem_polynomialClosure (A : Set (ι × ι → ℂ)) (X : Matrix ι ι ℂ)
    (h : ∀ j, 1 ≤ j → (fun p : ι × ι => (phi K)^[j] X p.1 p.2) ∈ SymPlGH.polynomialClosure A) :
    (fun p : ι × ι => piMat hK X p.1 p.2) ∈ SymPlGH.polynomialClosure A :=
  piMat_mem_of_closed hK (S := {Y | (fun p : ι × ι => Y p.1 p.2) ∈ SymPlGH.polynomialClosure A})
    ((isClosed_polynomialClosure A).preimage (by fun_prop)) X h

end SymPlGH.Hardness.Sorted.Channel
