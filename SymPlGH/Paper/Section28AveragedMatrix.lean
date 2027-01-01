module

public import SymPlGH.Paper.Section28AveragedKernel
/-!
# The averaged matrix keeps the entries and the kernel (Lemma 28.5)

Lemma 28.5 of the paper, the four clauses in one statement. Let `N` be a real matrix on the row
indices of the Hadamard factor `K`, positive semidefinite and with nonnegative entries, and put
`X := Φ^∞(N)` (`piMat`) and `f := tr(N)/m`.

* (i) `X` is real with nonnegative entries and positive semidefinite, every diagonal entry of
  it is `f`, and its rows have one sum, `m⁻¹ ∑_{s,s'} N(s, s')`.
* (ii) `X(a, a') ≥ N(a, a')/m²` for all `a, a'`; in particular `X(a, a') > 0` wherever
  `N(a, a') > 0`.
* (iii) every vector that `X` annihilates is annihilated by `N`; in particular equal rows of
  `X` at `a, a'` give equal rows of `N` at `a, a'`.
* (iv) if the diagonal entries of `N` are `0` or `1` and `0 < N(a, a') < 1`, then
  `0 < X(a, a') < f`, and `X` has two distinct positive eigenvalues (`IsPump X`).

For (iv): `X(a, a') = f` would make the rows of `X` at `a, a'` equal, hence those of `N` by
(iii), against `N(a, a) = 1 > N(a, a')`. If `X` had no second positive eigenvalue then
`X² = r X` with `r` the row sum, and `∑_c X(a, c)(f - X(a, c)) = f r - (X²)(a, a) = 0`, although
no term is negative and the term at `c = a'` is positive.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.AveragedMatrix

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.FiniteType
open SymPlGH.Paper.AveragedEntries SymPlGH.Paper.AveragedKernel
open Matrix
open scoped ComplexOrder BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}

/-- **Lemma 28.5 (the averaged matrix keeps the entries and the kernel).** -/
theorem averaged_matrix (hK : K.IsHadamard) [Nonempty ι] (N : Matrix ι ι ℝ)
    (psd : N.PosSemidef) (nn : ∀ a b, 0 ≤ N a b) :
    ∃ X : Matrix ι ι ℝ, X.map ((↑) : ℝ → ℂ) = piMat hK (N.map ((↑) : ℝ → ℂ)) ∧
      -- (i)
      ((∀ a b, 0 ≤ X a b) ∧ X.PosSemidef ∧
        (∀ a, X a a = N.trace / Fintype.card ι) ∧
        ∀ a, ∑ b, X a b = (∑ s, ∑ s', N s s') / Fintype.card ι) ∧
      -- (ii)
      ((∀ a a', N a a' / (Fintype.card ι : ℝ) ^ 2 ≤ X a a') ∧
        ∀ a a', 0 < N a a' → 0 < X a a') ∧
      -- (iii)
      ((∀ v : ι → ℂ, X.map ((↑) : ℝ → ℂ) *ᵥ v = 0 → N.map ((↑) : ℝ → ℂ) *ᵥ v = 0) ∧
        ∀ a a', (∀ b, X a b = X a' b) → ∀ b, N a b = N a' b) ∧
      -- (iv)
      ((∀ a, N a a = 0 ∨ N a a = 1) → ∀ a a', 0 < N a a' → N a a' < 1 →
        (0 < X a a' ∧ X a a' < N.trace / Fintype.card ι) ∧ IsPump X) := by
  set Nc : Matrix ι ι ℂ := N.map ((↑) : ℝ → ℂ) with hNc
  have hNcnn : ∀ s s', 0 ≤ Nc s s' := fun s s' => by
    simp only [hNc, Matrix.map_apply]; exact_mod_cast nn s s'
  set Xc := piMat hK Nc with hXc
  have hXcnn : ∀ a b, 0 ≤ Xc a b := fun a b => piMat_nonneg hK hNcnn a b
  let X : Matrix ι ι ℝ := Matrix.of fun a b => (Xc a b).re
  have hXX : X.map ((↑) : ℝ → ℂ) = Xc := by
    ext a b; exact (eq_ofReal_re_of_nonneg (hXcnn a b)).symm
  have hXab : ∀ a b, (X a b : ℂ) = Xc a b := fun a b => by
    have := congrFun (congrFun hXX a) b; simpa using this
  have hq : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have Xnn : ∀ a b, 0 ≤ X a b := fun a b => (Complex.nonneg_iff.mp (hXcnn a b)).1
  have Xpsd : X.PosSemidef := by
    apply posSemidef_of_map_ofReal
    rw [hXX]
    exact piMat_posSemidef hK (posSemidef_map_ofReal psd)
  have Xdiag : ∀ a, X a a = N.trace / Fintype.card ι := fun a => by
    have h := piMat_diag hK Nc a
    have ht : Nc.trace = (N.trace : ℂ) := by
      simp [hNc, Matrix.trace, Matrix.diag]
    rw [ht, ← hXc, ← hXab] at h
    have h' : (X a a : ℂ) = ((N.trace / Fintype.card ι : ℝ) : ℂ) := by
      rw [h]; push_cast; ring
    exact_mod_cast h'
  set ρ : ℝ := (∑ s, ∑ s', N s s') / Fintype.card ι with hρ
  have Xrow : ∀ a, ∑ b, X a b = ρ := fun a => by
    have h := piMat_rowSum hK Nc a
    rw [← hXc] at h
    have h' : ((∑ b, X a b : ℝ) : ℂ) = (ρ : ℂ) := by
      push_cast
      simp only [hXab, h, hρ, hNc, Matrix.map_apply]
      push_cast; ring
    exact_mod_cast h'
  have Xge : ∀ a a', N a a' / (Fintype.card ι : ℝ) ^ 2 ≤ X a a' := fun a a' => by
    have h := piMat_ge hK Nc hNcnn a a'
    rw [← hXc, ← hXab] at h
    have e : Nc a a' / ((Fintype.card ι : ℂ) ^ 2) =
        ((N a a' / (Fintype.card ι : ℝ) ^ 2 : ℝ) : ℂ) := by
      simp [hNc]
    rw [e] at h
    exact_mod_cast h
  have Xpos : ∀ a a', 0 < N a a' → 0 < X a a' := fun a a' h =>
    lt_of_lt_of_le (div_pos h (by positivity)) (Xge a a')
  have Xker : ∀ v : ι → ℂ, X.map ((↑) : ℝ → ℂ) *ᵥ v = 0 → Nc *ᵥ v = 0 := fun v hv => by
    rw [hXX] at hv
    exact piMat_kernel hK N psd nn v hv
  have Xrows : ∀ a a', (∀ b, X a b = X a' b) → ∀ b, N a b = N a' b := fun a a' h =>
    piMat_rows hK N psd nn a a' (fun b => by
      change Xc a b = Xc a' b
      rw [← hXab, ← hXab, h b])
  refine ⟨X, hXX, ⟨Xnn, Xpsd, Xdiag, Xrow⟩, ⟨Xge, Xpos⟩, ⟨Xker, Xrows⟩, ?_⟩
  intro hdiag a a' hpos hlt
  have hsym := symm_of_posSemidef psd
  have Xsym := symm_of_posSemidef Xpsd
  set f := N.trace / Fintype.card ι with hf
  -- the diagonal entries at `a` and `a'` are `1`
  have da : N a a = 1 := by
    rcases hdiag a with h | h
    · exact absurd (row_zero_of_diag psd h a') hpos.ne'
    · exact h
  have ftr : 1 ≤ N.trace := by
    rw [Matrix.trace]
    have := Finset.single_le_sum (f := fun i => N.diag i) (fun i _ => nn i i) (Finset.mem_univ a)
    simp only [Matrix.diag] at this ⊢
    linarith
  have fpos : 0 < f := div_pos (by linarith) hq
  have Xle : ∀ b c, X b c ≤ f := fun b c => le_of_diag Xpsd (Xdiag b) (Xdiag c)
  have Xaa' : 0 < X a a' := Xpos a a' hpos
  have Xlt : X a a' < f := by
    rcases (Xle a a').lt_or_eq with h | h
    · exact h
    · exfalso
      have rows := row_eq_of_diag Xpsd (Xdiag a) (Xdiag a') h
      have := Xrows a a' rows a
      rw [da, hsym] at this
      linarith
  refine ⟨⟨Xaa', Xlt⟩, ?_⟩
  by_contra hnp
  obtain ⟨c, hc⟩ := exists_sq_eq_smul_of_not_isPump X Xnn Xpsd hnp
  have ρpos : 0 < ρ := by
    rw [← Xrow a]
    exact lt_of_lt_of_le Xaa' (Finset.single_le_sum (fun b _ => Xnn a b) (Finset.mem_univ a'))
  -- `c = ρ`, from the vector of ones
  have hones : X *ᵥ (fun _ => (1 : ℝ)) = ρ • fun _ => 1 := by
    ext i; simp [Matrix.mulVec, dotProduct, Xrow i]
  have hcρ : c = ρ := by
    have h1 := congrArg (fun M => M *ᵥ (fun _ : ι => (1 : ℝ))) hc
    simp only [← Matrix.mulVec_mulVec, hones, Matrix.mulVec_smul, Matrix.smul_mulVec] at h1
    have := congrFun h1 a
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at this
    exact (mul_right_cancel₀ ρpos.ne' this).symm
  have sq : ∑ b, X a b * X a b = ρ * f := by
    have := congrFun (congrFun hc a) a
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hcρ, Xdiag a] at this
    rw [← this]
    exact Finset.sum_congr rfl fun b _ => by rw [Xsym b a]
  have zero : ∑ b, X a b * (f - X a b) = 0 := by
    have : ∑ b, X a b * (f - X a b) = f * ∑ b, X a b - ∑ b, X a b * X a b := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, sq, Xrow a]; ring
  have term := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
    mul_nonneg (Xnn a b) (sub_nonneg.mpr (Xle a b)))).mp zero a' (Finset.mem_univ a')
  have : 0 < X a a' * (f - X a a') := mul_pos Xaa' (sub_pos.mpr Xlt)
  linarith

end SymPlGH.Paper.AveragedMatrix
