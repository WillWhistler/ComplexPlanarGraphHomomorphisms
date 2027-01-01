module

public import SymPlGH.Paper.Section15StepsPiecesScalar
public import Mathlib.Analysis.Matrix.Spectrum
public import SymPlGH.Paper.Section15PiecesClose

/-!
# A central element of the algebra of numberings is a scalar on every simple summand

For an algebra in coordinates with its laws (`NumberingAlgebra.Laws`: associative, unital, with `l(a)^* = l(a^*)`), a
central element `x` and a minimal central projection `k` (a nonzero central projection with no central projection
strictly between `0` and `k`): `x k = c k` for a number `c` (`NumberingAlgebra.central_mul_minimal`).

The proof is spectral. A self-adjoint central `h` with `h k = h` acts on the left by a Hermitian matrix `l(h)`; its
spectral projections `E_μ` commute with every matrix commuting with `l(h)`, in particular with the left and right
multiplications, so they are the left multiplications by central projections (`spectralProj_commute`); for `μ ≠ 0`
they lie below `k`, so each is `0` or `l(k)`, and `l(h) = Σ_μ μ E_μ` is a multiple of `l(k)`. A central `x` is the sum
of two such self-adjoint parts.

Paper: Lemma 15.17(b) (the simple summands of `𝒩`), Lemma 15.70.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix ComplexOrder

section Spectral

variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℂ} (hA : A.IsHermitian)

/-- **The spectral projection of a Hermitian matrix** at a number `μ`: `U diag([λ_i = μ]) U^*`. -/
def spectralProj (μ : ℂ) : Matrix X X ℂ :=
  (hA.eigenvectorUnitary : Matrix X X ℂ) * diagonal (fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = μ then 1 else 0) *
    star (hA.eigenvectorUnitary : Matrix X X ℂ)

theorem eigen_unitary_star_mul : star (hA.eigenvectorUnitary : Matrix X X ℂ) * (hA.eigenvectorUnitary : Matrix X X ℂ) = 1 :=
  Unitary.coe_star_mul_self _

theorem eigen_unitary_mul_star : (hA.eigenvectorUnitary : Matrix X X ℂ) * star (hA.eigenvectorUnitary : Matrix X X ℂ) = 1 :=
  Unitary.coe_mul_star_self _

theorem spectral_eq : A = (hA.eigenvectorUnitary : Matrix X X ℂ) *
    diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star (hA.eigenvectorUnitary : Matrix X X ℂ) := by
  conv_lhs => rw [hA.spectral_theorem]
  rfl

theorem spectralProj_idem (μ : ℂ) : spectralProj hA μ * spectralProj hA μ = spectralProj hA μ := by
  unfold spectralProj
  set U := (hA.eigenvectorUnitary : Matrix X X ℂ)
  have hU := eigen_unitary_star_mul hA
  calc U * diagonal (fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = μ then (1 : ℂ) else 0) * star U *
        (U * diagonal (fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = μ then (1 : ℂ) else 0) * star U)
      = U * (diagonal (fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = μ then (1 : ℂ) else 0) * (star U * U) *
          diagonal (fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = μ then (1 : ℂ) else 0)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, diagonal_mul_diagonal]
        congr 3
        funext i
        split_ifs <;> simp

theorem spectralProj_mul_ne {μ ν : ℂ} (h : μ ≠ ν) : spectralProj hA μ * spectralProj hA ν = 0 := by
  unfold spectralProj
  set U := (hA.eigenvectorUnitary : Matrix X X ℂ)
  have hU := eigen_unitary_star_mul hA
  calc U * diagonal (fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = μ then (1 : ℂ) else 0) * star U *
        (U * diagonal (fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = ν then (1 : ℂ) else 0) * star U)
      = U * (diagonal (fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = μ then (1 : ℂ) else 0) * (star U * U) *
          diagonal (fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = ν then (1 : ℂ) else 0)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by
        rw [hU, Matrix.mul_one, diagonal_mul_diagonal]
        have e : (fun i => (if ((hA.eigenvalues i : ℝ) : ℂ) = μ then (1 : ℂ) else 0) *
            (if ((hA.eigenvalues i : ℝ) : ℂ) = ν then (1 : ℂ) else 0)) = 0 := by
          funext i
          by_cases h1 : ((hA.eigenvalues i : ℝ) : ℂ) = μ
          · have h2 : ¬ ((hA.eigenvalues i : ℝ) : ℂ) = ν := fun h2 => h (h1.symm.trans h2)
            simp [h1, h2, h]
          · simp [h1]
        rw [e]
        simp

theorem spectralProj_herm (μ : ℂ) : (spectralProj hA μ)ᴴ = spectralProj hA μ := by
  unfold spectralProj
  have hs : (star fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = μ then (1 : ℂ) else 0) =
      fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = μ then (1 : ℂ) else 0 := by
    funext i
    simp only [Pi.star_apply]
    split_ifs <;> simp
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, diagonal_conjTranspose, hs]
  simp only [← Matrix.star_eq_conjTranspose, star_star, Matrix.mul_assoc]

theorem mul_spectralProj (μ : ℂ) : A * spectralProj hA μ = μ • spectralProj hA μ := by
  refine (congrArg (· * spectralProj hA μ) (spectral_eq hA)).trans ?_
  unfold spectralProj
  set U := (hA.eigenvectorUnitary : Matrix X X ℂ)
  have hU := eigen_unitary_star_mul hA
  calc U * diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * star U *
        (U * diagonal (fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = μ then (1 : ℂ) else 0) * star U)
      = U * (diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * (star U * U) *
          diagonal (fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = μ then (1 : ℂ) else 0)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = μ • (U * diagonal (fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = μ then (1 : ℂ) else 0) * star U) := by
        rw [hU, Matrix.mul_one, diagonal_mul_diagonal, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
        congr 3
        funext i
        by_cases h1 : ((hA.eigenvalues i : ℝ) : ℂ) = μ
        · simp [h1]
        · simp [h1]

/-- The finite set of the eigenvalues. -/
def eigenSet : Finset ℂ := Finset.univ.image fun i => ((hA.eigenvalues i : ℝ) : ℂ)

theorem sum_spectralProj_smul : ∑ μ ∈ eigenSet hA, μ • spectralProj hA μ = A := by
  refine Eq.trans ?_ (spectral_eq hA).symm
  unfold spectralProj
  set U := (hA.eigenvectorUnitary : Matrix X X ℂ)
  have hd : ∑ μ ∈ eigenSet hA, μ • diagonal (fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = μ then (1 : ℂ) else 0) =
      diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp [eigenSet]
    · simp [Matrix.smul_apply, diagonal_apply_ne _ hij]
  rw [← hd]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]

/-- **A matrix commuting with a Hermitian matrix commutes with its spectral projections.** -/
theorem spectralProj_commute {B : Matrix X X ℂ} (hB : B * A = A * B) (μ : ℂ) :
    B * spectralProj hA μ = spectralProj hA μ * B := by
  set U := (hA.eigenvectorUnitary : Matrix X X ℂ) with hUdef
  have hU := eigen_unitary_star_mul hA
  have hU' := eigen_unitary_mul_star hA
  set Dg : Matrix X X ℂ := diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) with hDg
  set Pg : Matrix X X ℂ := diagonal (fun i => if ((hA.eigenvalues i : ℝ) : ℂ) = μ then (1 : ℂ) else 0) with hPg
  have hA' : A = U * Dg * star U := spectral_eq hA
  set B' := star U * B * U with hB'
  have hBD : B' * Dg = Dg * B' := by
    have e1 : B' * Dg = star U * (B * A) * U := by
      rw [hA', hB']; simp only [Matrix.mul_assoc]; rw [hU, Matrix.mul_one]
    have e2 : Dg * B' = star U * (A * B) * U := by
      rw [hA', hB']; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU, Matrix.one_mul]
    rw [e1, e2, hB]
  have hBP : B' * Pg = Pg * B' := by
    ext i j
    have e := congrFun (congrFun hBD i) j
    simp only [hDg, hPg, Matrix.mul_diagonal, Matrix.diagonal_mul] at e ⊢
    by_cases hb : B' i j = 0
    · simp [hb]
    · have hij : ((hA.eigenvalues j : ℝ) : ℂ) = ((hA.eigenvalues i : ℝ) : ℂ) := by
        have := mul_left_cancel₀ hb (e.trans (mul_comm _ _))
        exact this
      rw [hij, mul_comm]
  have hBB : B = U * B' * star U := by
    rw [hB']; simp only [Matrix.mul_assoc]; rw [hU', Matrix.mul_one, ← Matrix.mul_assoc, hU', Matrix.one_mul]
  show B * (U * Pg * star U) = U * Pg * star U * B
  calc B * (U * Pg * star U) = U * (B' * Pg) * star U := by
        rw [hBB]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U) U, hU, Matrix.one_mul]
    _ = U * (Pg * B') * star U := by rw [hBP]
    _ = U * Pg * star U * B := by
        conv_rhs => rw [hBB]
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (star U) U, hU, Matrix.one_mul]

end Spectral

namespace NumberingAlgebra

variable {X : Type} [Fintype X] [DecidableEq X] {N : NumberingAlgebra X}

theorem nlmul_add (a b : X → ℂ) : N.nlmul (a + b) = N.nlmul a + N.nlmul b := by
  ext i j
  simp [nlmul, mul_add, Finset.sum_add_distrib]

theorem nlmul_smul (c : ℂ) (a : X → ℂ) : N.nlmul (c • a) = c • N.nlmul a := by
  ext i j
  simp only [nlmul, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem nlmul_unit (hN : N.Laws) : N.nlmul N.unit = 1 :=
  matrix_ext_mulVec fun v => by rw [nlmul_mulVec, hN.unit_nprod, Matrix.one_mulVec]

theorem nlmul_mul_nrmul (hN : N.Laws) (a b : X → ℂ) : N.nlmul a * N.nrmul b = N.nrmul b * N.nlmul a :=
  matrix_ext_mulVec fun v => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, nrmul_mulVec, nlmul_mulVec, nlmul_mulVec, nrmul_mulVec,
      hN.assoc]

theorem nstar_add (hN : N.Laws) (a b : X → ℂ) : N.star (a + b) = N.star a + N.star b :=
  nlmul_injective hN (by rw [← hN.nlmul_adj, nlmul_add, Matrix.conjTranspose_add, hN.nlmul_adj, hN.nlmul_adj,
    nlmul_add])

theorem nstar_smul (hN : N.Laws) (c : ℂ) (a : X → ℂ) : N.star (c • a) = Star.star c • N.star a :=
  nlmul_injective hN (by rw [← hN.nlmul_adj, nlmul_smul, Matrix.conjTranspose_smul, hN.nlmul_adj, nlmul_smul])

theorem nstar_star (hN : N.Laws) (a : X → ℂ) : N.star (N.star a) = a :=
  nlmul_injective hN (by rw [← hN.nlmul_adj, ← hN.nlmul_adj, Matrix.conjTranspose_conjTranspose])

theorem nstar_nprod (hN : N.Laws) (a b : X → ℂ) : N.star (N.nprod a b) = N.nprod (N.star b) (N.star a) :=
  nlmul_injective hN (by rw [← hN.nlmul_adj, nlmul_nprod hN, Matrix.conjTranspose_mul, hN.nlmul_adj, hN.nlmul_adj,
    nlmul_nprod hN])

theorem ncentral_add {x y : X → ℂ} (hx : N.IsCentralElem x) (hy : N.IsCentralElem y) : N.IsCentralElem (x + y) :=
  fun a => by
    have e1 : ∀ u v : X → ℂ, N.nprod (u + v) a = N.nprod u a + N.nprod v a := fun u v => by
      funext i; simp [nprod, mul_add, add_mul, Finset.sum_add_distrib]
    have e2 : ∀ u v : X → ℂ, N.nprod a (u + v) = N.nprod a u + N.nprod a v := fun u v => by
      funext i; simp [nprod, mul_add, Finset.sum_add_distrib]
    rw [e1, e2, hx a, hy a]

theorem ncentral_smul (c : ℂ) {x : X → ℂ} (hx : N.IsCentralElem x) : N.IsCentralElem (c • x) :=
  fun a => by rw [nprod_smul_left, nprod_smul_right, hx a]

theorem central_star (hN : N.Laws) {y : X → ℂ} (hy : N.IsCentralElem y) : N.IsCentralElem (N.star y) := fun a => by
  have e := hy (N.star a)
  calc N.nprod (N.star y) a = N.star (N.nprod (N.star a) y) := by rw [nstar_nprod hN, nstar_star hN]
    _ = N.star (N.nprod y (N.star a)) := by rw [e]
    _ = N.nprod a (N.star y) := by rw [nstar_nprod hN, nstar_star hN]

theorem central_nprod (hN : N.Laws) {x y : X → ℂ} (hx : N.IsCentralElem x) (hy : N.IsCentralElem y) :
    N.IsCentralElem (N.nprod x y) := fun a => by
  rw [hN.assoc, hy a, ← hN.assoc, hx a, hN.assoc]

/-- **A self-adjoint central element below a minimal central projection is a scalar multiple of it.** -/
theorem herm_central_scalar (hN : N.Laws) {h k : X → ℂ} (hc : N.IsCentralElem h) (hs : N.star h = h)
    (hk : N.IsCentralProj k) (hmin : ∀ k', N.IsCentralProj k' → N.Le k' k → k' = 0 ∨ k' = k)
    (hhk : N.nprod h k = h) : ∃ c : ℂ, h = c • k := by
  have hA : (N.nlmul h).IsHermitian := by
    show (N.nlmul h)ᴴ = N.nlmul h
    rw [hN.nlmul_adj, hs]
  set A := N.nlmul h with hAdef
  have hAk : A * N.nlmul k = A := by rw [hAdef, ← nlmul_nprod hN, hhk]
  -- the spectral projections are left multiplications by central projections
  have hE : ∀ μ, ∃ e, N.IsCentralProj e ∧ spectralProj hA μ = N.nlmul e := by
    intro μ
    have hl : ∀ a, spectralProj hA μ * N.nlmul a = N.nlmul a * spectralProj hA μ := fun a =>
      (spectralProj_commute hA (B := N.nlmul a) (by
        rw [hAdef, ← nlmul_nprod hN, ← nlmul_nprod hN, hc a]) μ).symm
    have hr : ∀ a, spectralProj hA μ * N.nrmul a = N.nrmul a * spectralProj hA μ := fun a =>
      (spectralProj_commute hA (B := N.nrmul a) (nlmul_mul_nrmul hN h a).symm μ).symm
    obtain ⟨he, hce⟩ := eq_nlmul_of_commute hN hl hr
    set e := spectralProj hA μ *ᵥ N.unit
    refine ⟨e, ⟨hce, ?_, ?_⟩, he⟩
    · apply nlmul_injective hN
      rw [nlmul_nprod hN, ← he, spectralProj_idem]
    · apply nlmul_injective hN
      rw [← hN.nlmul_adj, ← he, spectralProj_herm]
  have hcases : ∀ μ, μ ≠ 0 → spectralProj hA μ = 0 ∨ spectralProj hA μ = N.nlmul k := by
    intro μ hμ
    obtain ⟨e, hep, he⟩ := hE μ
    have hle : N.Le e k := by
      apply nlmul_injective hN
      rw [nlmul_nprod hN, ← he]
      have h1 : spectralProj hA μ = μ⁻¹ • (spectralProj hA μ * A) := by
        have hcomm : spectralProj hA μ * A = A * spectralProj hA μ := (spectralProj_commute hA rfl μ).symm
        rw [hcomm, mul_spectralProj, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h1, Matrix.smul_mul, Matrix.mul_assoc, hAk]
    rcases hmin e hep hle with h0 | h0
    · left; rw [he, h0]; ext i j; simp [nlmul]
    · right; rw [he, h0]
  refine ⟨∑ μ ∈ (eigenSet hA).filter (fun μ => μ ≠ 0 ∧ spectralProj hA μ = N.nlmul k), μ, ?_⟩
  apply nlmul_injective hN
  rw [nlmul_smul, Finset.sum_smul]
  refine (sum_spectralProj_smul hA).symm.trans ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ = 0
  · simp [hμ]
  · rcases hcases μ hμ with h0 | h0
    · have : ¬ (μ ≠ 0 ∧ spectralProj hA μ = N.nlmul k) ∨ N.nlmul k = 0 := by
        by_cases hkz : N.nlmul k = 0
        · exact Or.inr hkz
        · exact Or.inl fun h' => hkz (h'.2 ▸ h0)
      rcases this with h' | h'
      · rw [if_neg h', h0, smul_zero]
      · split_ifs <;> simp [h0, h']
    · rw [if_pos ⟨hμ, h0⟩, h0]

/-- **A central element is a scalar on every simple summand**: for a minimal central projection `k` (a central
projection with no central projection strictly between `0` and `k`), `x k = c k`. -/
theorem central_mul_minimal (hN : N.Laws) {x k : X → ℂ} (hx : N.IsCentralElem x) (hk : N.IsCentralProj k)
    (hmin : ∀ k', N.IsCentralProj k' → N.Le k' k → k' = 0 ∨ k' = k) : ∃ c : ℂ, N.nprod x k = c • k := by
  set y := N.nprod x k with hy
  have hyc : N.IsCentralElem y := central_nprod hN hx hk.central
  have hyk : N.nprod y k = y := by rw [hy, hN.assoc, hk.idem]
  have hsc : N.IsCentralElem (N.star y) := central_star hN hyc
  have hsk : N.nprod (N.star y) k = N.star y := by
    conv_lhs => rw [← hk.adj]
    rw [← nstar_nprod hN, hk.central y, hyk]
  have hkadd : ∀ u v : X → ℂ, N.nprod (u + v) k = N.nprod u k + N.nprod v k := fun u v => by
    funext i; simp [nprod, mul_add, add_mul, Finset.sum_add_distrib]
  set h₁ : X → ℂ := (1 / 2 : ℂ) • (y + N.star y) with hh₁
  set h₂ : X → ℂ := (-Complex.I / 2) • (y + (-1 : ℂ) • N.star y) with hh₂
  have c₁ := herm_central_scalar hN (h := h₁) (ncentral_smul _ (ncentral_add hyc hsc))
    (by rw [nstar_smul hN, nstar_add hN, nstar_star hN, add_comm]; congr 1; simp) hk hmin
    (by rw [nprod_smul_left, hkadd, hyk, hsk])
  have c₂ := herm_central_scalar hN (h := h₂) (ncentral_smul _ (ncentral_add hyc (ncentral_smul _ hsc)))
    (by
      rw [nstar_smul hN, nstar_add hN, nstar_smul hN, nstar_star hN]
      ext i
      simp only [hh₂, Pi.smul_apply, Pi.add_apply, smul_eq_mul, star_div₀, star_neg, Complex.star_def,
        Complex.conj_I, map_one, map_neg, map_ofNat]
      ring)
    hk hmin (by rw [nprod_smul_left, hkadd, nprod_smul_left, hyk, hsk])
  obtain ⟨a₁, ha₁⟩ := c₁
  obtain ⟨a₂, ha₂⟩ := c₂
  refine ⟨a₁ + Complex.I * a₂, ?_⟩
  have e : y = h₁ + Complex.I • h₂ := by
    ext i
    simp only [hh₁, hh₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [e, ha₁, ha₂, smul_smul, ← add_smul]

end NumberingAlgebra

namespace NumberingAlgebra

variable {X : Type} [Fintype X] [DecidableEq X] {N : NumberingAlgebra X}

open scoped Kronecker

/-- **A further cut by a central selector agrees with the piece on every simple summand that it meets** (Lemma
15.17(b)): for a piece `D` (on `𝒩 ⊗ Y`), an idempotent `P` commuting with it and acting on it as the left
multiplication by a central element `g` of `𝒩`, `P D = (l(g) ⊗ 1) D`, and a minimal central projection `k`, either
`(l(k) ⊗ 1) P D = 0` or `(l(k) ⊗ 1) P D = (l(k) ⊗ 1) D`. -/
theorem furtherCut_minimal (hN : N.Laws) {Y : Type} [Fintype Y] [DecidableEq Y] {g k : X → ℂ}
    (hg : N.IsCentralElem g) (hk : N.IsCentralProj k)
    (hmin : ∀ k', N.IsCentralProj k' → N.Le k' k → k' = 0 ∨ k' = k)
    {PZ D3 : Matrix (X × Y) (X × Y) ℂ} (hsel : PZ * D3 = (N.nlmul g ⊗ₖ (1 : Matrix Y Y ℂ)) * D3)
    (hcomm : PZ * D3 = D3 * PZ) (hPZ : PZ * PZ = PZ)
    (hne : (N.nlmul k ⊗ₖ (1 : Matrix Y Y ℂ)) * (PZ * D3) ≠ 0) :
    (N.nlmul k ⊗ₖ (1 : Matrix Y Y ℂ)) * (PZ * D3) = (N.nlmul k ⊗ₖ (1 : Matrix Y Y ℂ)) * D3 := by
  obtain ⟨c, hc⟩ := central_mul_minimal hN hg hk hmin
  refine SymPlGH.Paper.Section15.furtherCut_eq _ _ PZ D3 c ?_ hsel hcomm hPZ hne
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← nlmul_nprod hN, ← hg k, hc, nlmul_smul, Matrix.smul_kronecker]

end NumberingAlgebra

end SymPlGH.Paper.Section15Steps
