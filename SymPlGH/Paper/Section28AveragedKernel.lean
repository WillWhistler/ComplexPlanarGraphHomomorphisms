module

public import SymPlGH.Paper.Section28AveragedEntries
public import SymPlGH.Hardness.Sorted.PumpRank

/-!
# The averaged matrix keeps the kernel (Lemma 28.5(iii))

Lemma 28.5(iii) of the paper: let `N` be a real matrix on the row indices of the Hadamard factor,
positive semidefinite and with nonnegative entries, and `X := Φ^∞(N)`. Every vector that `X`
annihilates is annihilated by `N`; in particular, if the rows of `X` at `a` and `a'` are equal,
so are the rows of `N`.

Let `Q` be the orthogonal projection on the kernel of `X`, built from a unitary diagonalization of
`X`. Every quotient of two columns is an eigenvector of `X`, hence of `Q`, so `Φ^∞(Q) = Q`; as
`Φ^∞` is symmetric in the coordinates, `∑ N ∘ Q = ∑ X ∘ Q = tr(X Q) = 0`. So `tr(Q N Q) = 0`,
the positive semidefinite matrix `Q N Q` is zero, and `v* N v = 0` for every `v` in the kernel.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.AveragedKernel

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.Paper.AveragingLimit
open SymPlGH.Paper.AveragedEntries
open Matrix
open scoped ComplexConjugate Matrix ComplexOrder BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}
variable (hK : K.IsHadamard) [Nonempty ι]
include hK

/-- `∑ N ∘ Y = ∑ Φ^∞(N) ∘ Y` for every `Y` fixed by `Φ^∞`. -/
theorem sum_mul_piMat (N Y : Matrix ι ι ℂ) (hY : piMat hK Y = Y) :
    ∑ a, ∑ b, N a b * Y a b = ∑ a, ∑ b, piMat hK N a b * Y a b := by
  have hYc : ∀ i : ι × ι, Y i.1 i.2 = ∑ j, Y j.1 j.2 * projEntry hK j i := fun i => by
    conv_lhs => rw [← hY]
    rw [piMat_apply hK, proj_vec_apply hK]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  simp only [piMat_apply hK, proj_vec_apply hK]
  conv_lhs => arg 2; ext i; rw [hYc i, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [projEntry_symm hK j i]
  ring

/-- **Lemma 28.5(iii).** If `X = Φ^∞(N)` annihilates `v`, so does `N`. -/
theorem piMat_kernel (N : Matrix ι ι ℝ) (psd : N.PosSemidef) (nn : ∀ a b, 0 ≤ N a b)
    (v : ι → ℂ) (hv : piMat hK (N.map (↑)) *ᵥ v = 0) : N.map (↑) *ᵥ v = 0 := by
  set Nc : Matrix ι ι ℂ := N.map (↑) with hNc
  have hNpsd : Nc.PosSemidef := posSemidef_map_ofReal psd
  set X := piMat hK Nc with hXdef
  have hXpsd : X.PosSemidef := piMat_posSemidef hK hNpsd
  have hA := hXpsd.isHermitian
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam : ι → ℂ := RCLike.ofReal ∘ hA.eigenvalues with hlam
  have hspec : X = U * diagonal lam * star U := hA.spectral_theorem
  set z : ι → ℂ := fun j => if hA.eigenvalues j = 0 then 1 else 0 with hz
  set Q : Matrix ι ι ℂ := U * diagonal z * star U with hQ
  -- the eigen-equations seen through `U`
  have reduce : ∀ (w : ι → ℂ) (μ : ℂ), X *ᵥ w = μ • w →
      ∀ j, (hA.eigenvalues j : ℂ) * (star U *ᵥ w) j = μ * (star U *ᵥ w) j := by
    intro w μ hw j
    have h := congrArg (fun u => star U *ᵥ u) hw
    simp only [hspec, mulVec_mulVec, mulVec_smul] at h
    rw [show star U * (U * diagonal lam * star U) = diagonal lam * star U by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]] at h
    rw [← mulVec_mulVec] at h
    have := congrFun h j
    rw [mulVec_diagonal] at this
    simpa [hlam] using this
  have Qw : ∀ w : ι → ℂ, Q *ᵥ w = U *ᵥ (fun j => z j * (star U *ᵥ w) j) := by
    intro w
    rw [hQ, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 1
    ext j
    rw [mulVec_diagonal]
  have Uw : ∀ w : ι → ℂ, U *ᵥ (star U *ᵥ w) = w := by
    intro w; rw [mulVec_mulVec, hUU', one_mulVec]
  -- on the kernel `Q` is the identity, on the other eigenvectors zero
  have Qker : ∀ w : ι → ℂ, X *ᵥ w = 0 → Q *ᵥ w = w := by
    intro w hw
    have h := reduce w 0 (by rw [hw, zero_smul])
    rw [Qw]
    conv_rhs => rw [← Uw w]
    congr 1
    ext j
    have := h j
    simp only [zero_mul] at this
    by_cases hj : hA.eigenvalues j = 0
    · simp [hz, hj]
    · have : (star U *ᵥ w) j = 0 := by
        rcases mul_eq_zero.mp this with h1 | h1
        · exact absurd (by exact_mod_cast h1) hj
        · exact h1
      simp [hz, hj, this]
  have Qoff : ∀ (w : ι → ℂ) (μ : ℂ), μ ≠ 0 → X *ᵥ w = μ • w → Q *ᵥ w = 0 := by
    intro w μ hμ hw
    have h := reduce w μ hw
    rw [Qw]
    have : (fun j => z j * (star U *ᵥ w) j) = 0 := by
      ext j
      by_cases hj : hA.eigenvalues j = 0
      · have := h j
        simp only [hj, Complex.ofReal_zero, zero_mul] at this
        have h0 : (star U *ᵥ w) j = 0 := by
          rcases mul_eq_zero.mp this.symm with h1 | h1
          · exact absurd h1 hμ
          · exact h1
        simp [h0]
      · simp [hz, hj]
    rw [this, mulVec_zero]
  -- `Q` is fixed by `Φ^∞`
  have hQfix : piMat hK Q = Q := by
    refine piMat_of_eigenAll hK fun c d => ?_
    obtain ⟨μ, hμ⟩ := piMat_mulVec_w hK Nc c d
    by_cases h0 : μ = 0
    · refine ⟨1, ?_⟩
      rw [one_smul]
      exact Qker _ (by rw [hμ, h0, zero_smul])
    · exact ⟨0, by rw [zero_smul]; exact Qoff _ μ h0 hμ⟩
  -- `X Q = 0`, `Qᴴ = Q`, `Q Q = Q`
  have hzz : ∀ j, z j * z j = z j := fun j => by simp only [hz]; split_ifs <;> simp
  have hlz : ∀ j, lam j * z j = 0 := fun j => by
    simp only [hz, hlam, Function.comp_apply]; split_ifs with hj <;> simp [hj]
  have hXQ : X * Q = 0 := by
    rw [hspec, hQ]
    calc U * diagonal lam * star U * (U * diagonal z * star U)
        = U * (diagonal lam * (star U * U) * diagonal z) * star U := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [hUU, Matrix.mul_one, diagonal_mul_diagonal]
          have : (fun j => lam j * z j) = 0 := funext hlz
          rw [this]
          simp
  have hzs : star z = z := by
    ext j
    simp only [Pi.star_apply, hz]
    split_ifs <;> simp
  have hQh : Qᴴ = Q := by
    rw [hQ, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose, hzs,
      ← star_eq_conjTranspose, star_star, ← star_eq_conjTranspose, Matrix.mul_assoc]
  have hQQ : Q * Q = Q := by
    rw [hQ]
    calc U * diagonal z * star U * (U * diagonal z * star U)
        = U * (diagonal z * (star U * U) * diagonal z) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * diagonal z * star U := by
          rw [hUU, Matrix.mul_one, diagonal_mul_diagonal, funext hzz, Matrix.mul_assoc]
  -- symmetry of `X` and `N`
  have hXr : ∀ a b, X a b = ((X a b).re : ℂ) := fun a b =>
    eq_ofReal_re_of_nonneg (piMat_nonneg hK (fun s s' => by simp [hNc, nn]) a b)
  have hXs : ∀ a b, X a b = X b a := by
    intro a b
    have h := congrFun (congrFun hA.eq a) b
    rw [conjTranspose_apply] at h
    rw [← h, hXr b a, Complex.star_def, Complex.conj_ofReal, ← hXr b a]
  have hNs : ∀ a b, Nc a b = Nc b a := fun a b => by
    simp [hNc, symm_of_posSemidef psd a b]
  -- `tr(N Q) = 0`
  have htrX : ∑ a, ∑ b, X a b * Q a b = 0 := by
    have : ∑ a, ∑ b, X a b * Q a b = (X * Q).trace := by
      rw [Matrix.trace, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hXs a b]
    rw [this, hXQ, trace_zero]
  have htrN : (Nc * Q).trace = 0 := by
    have h := sum_mul_piMat hK Nc Q hQfix
    rw [htrX] at h
    rw [← h, Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    beta_reduce
    rw [hNs b a]
  -- `Qᴴ N Q = 0`
  have hpsd : (Qᴴ * Nc * Q).PosSemidef := hNpsd.conjTranspose_mul_mul_same Q
  have htr : (Qᴴ * Nc * Q).trace = 0 := by
    rw [trace_mul_cycle, hQh, hQQ, trace_mul_comm, htrN]
  have hzero := (hpsd.trace_eq_zero_iff).mp htr
  -- `v* N v = 0`
  have hQv := Qker v hv
  have hquad : star v ⬝ᵥ Nc *ᵥ v = 0 := by
    have : star v ⬝ᵥ (Qᴴ * Nc * Q) *ᵥ v = star v ⬝ᵥ Nc *ᵥ v := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hQv, dotProduct_mulVec, ← star_mulVec, hQv]
    rw [← this, hzero, zero_mulVec, dotProduct_zero]
  exact (hNpsd.dotProduct_mulVec_zero_iff).mp hquad

/-- **Lemma 28.5(iii), second half**: if the rows of `X = Φ^∞(N)` at `a` and `a'` are equal, so
are the rows of `N`. -/
theorem piMat_rows (N : Matrix ι ι ℝ) (psd : N.PosSemidef) (nn : ∀ a b, 0 ≤ N a b) (a a' : ι)
    (h : ∀ b, piMat hK (N.map (↑)) a b = piMat hK (N.map (↑)) a' b) : ∀ b, N a b = N a' b := by
  set X := piMat hK (N.map ((↑) : ℝ → ℂ))
  have hNpsd : (N.map ((↑) : ℝ → ℂ)).PosSemidef := posSemidef_map_ofReal psd
  have hA := (piMat_posSemidef hK hNpsd).isHermitian
  have hXr : ∀ a b, X a b = ((X a b).re : ℂ) := fun a b =>
    eq_ofReal_re_of_nonneg (piMat_nonneg hK (fun s s' => by simp [nn]) a b)
  have hXs : ∀ a b, X a b = X b a := by
    intro a b
    have hh : star (X b a) = X a b := by
      have := congrFun (congrFun hA.eq a) b
      rwa [conjTranspose_apply] at this
    rw [← hh, hXr b a, Complex.star_def, Complex.conj_ofReal, ← hXr b a]
  set v : ι → ℂ := Pi.single a 1 - Pi.single a' 1
  have hv : X *ᵥ v = 0 := by
    ext b
    simp only [v, mulVec_sub, mulVec_single_one, Pi.sub_apply, col_apply, Pi.zero_apply]
    rw [hXs b a, hXs b a', h b, sub_self]
  have hN := piMat_kernel hK N psd nn v hv
  intro b
  have := congrFun hN b
  simp only [v, mulVec_sub, mulVec_single_one, Pi.sub_apply, col_apply, Pi.zero_apply,
    Matrix.map_apply] at this
  have e : N b a = N b a' := by exact_mod_cast sub_eq_zero.mp this
  rw [symm_of_posSemidef psd a b, e, symm_of_posSemidef psd b a']

end SymPlGH.Paper.AveragedKernel
