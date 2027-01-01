module

public import SymPlGH.Decision.Spaces.Pair.RangeIsometry
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The pin corners of the strand are full, and its central idempotents are sums of pin blocks
(Lemmas 15.17 and 15.16)

See Lemmas 15.17 and 15.16.

Let `Q_t` be orthogonal projections summing to `1` (the junction blocks of the strand), commuting with a subspace
`𝒞` of matrices (the host read on the strand). Then `𝒞` lies in the block-diagonal matrices `⊕_t Q_t M Q_t`, of
dimension `Σ_t (Tr Q_t)²` (`blockDiag`, `finrank_blockDiag_range`).

* `PinCorners.corner_mem_of_finrank`: **if `dim 𝒞 ≥ Σ_t (Tr Q_t)²`, every pin corner is full**: `Q_t y Q_t ∈ 𝒞` for
  every matrix `y`;
* `PinCorners.idem_mul_pin_of_central`: then an idempotent commuting with `𝒞` cuts every pin block to the
  block or to zero: the central idempotents of the strand are sums of pin blocks, the hypothesis `hmin` of
  `CentralBlocks.pinSupport_eq_orbit` for every pin block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

namespace PinCorners

variable {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
  (Q : T → Matrix κ κ ℂ) (hherm : ∀ t, (Q t)ᴴ = Q t) (horth : ∀ t s, Q t * Q s = if t = s then Q t else 0)
  (hsum : ∑ t, Q t = 1)

/-- The block-diagonal map `X ↦ Σ_t v_t X_t v_tᴴ` for isometries `v_t` onto the pin blocks. -/
def blockDiag {r : T → ℕ} (v : ∀ t, Matrix κ (Fin (r t)) ℂ) :
    ((t : T) → Matrix (Fin (r t)) (Fin (r t)) ℂ) →ₗ[ℂ] Matrix κ κ ℂ where
  toFun X := ∑ t, v t * X t * (v t)ᴴ
  map_add' X Y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp

variable {Q}

section Iso

variable {r : T → ℕ} {v : ∀ t, Matrix κ (Fin (r t)) ℂ} (hv : ∀ t, (v t)ᴴ * v t = 1) (hvv : ∀ t, v t * (v t)ᴴ = Q t)
include hv hvv

theorem vH_mul_Q (t : T) : (v t)ᴴ * Q t = (v t)ᴴ := by
  rw [← hvv t, ← Matrix.mul_assoc, hv t, Matrix.one_mul]

theorem Q_mul_v (t : T) : Q t * v t = v t := by
  rw [← hvv t, Matrix.mul_assoc, hv t, Matrix.mul_one]

include horth in
theorem vH_mul_v_ne {t s : T} (h : t ≠ s) : (v t)ᴴ * v s = 0 := by
  rw [← vH_mul_Q hv hvv t, ← Q_mul_v hv hvv s, Matrix.mul_assoc, ← Matrix.mul_assoc (Q t), horth, ite_eq_right h,
    Matrix.zero_mul, Matrix.mul_zero]

include horth in
theorem vH_blockDiag (X : (t : T) → Matrix (Fin (r t)) (Fin (r t)) ℂ) (t : T) :
    (v t)ᴴ * blockDiag v X * v t = X t := by
  change (v t)ᴴ * (∑ s, v s * X s * (v s)ᴴ) * v t = X t
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single t]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv t, Matrix.one_mul, Matrix.mul_assoc, hv t, Matrix.mul_one]
  · intro s _ hs
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, vH_mul_v_ne horth hv hvv (Ne.symm hs), Matrix.zero_mul,
      Matrix.zero_mul, Matrix.zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

include horth in
theorem blockDiag_injective : Function.Injective (blockDiag v) := by
  intro X Y h
  funext t
  rw [← vH_blockDiag horth hv hvv X t, h, vH_blockDiag horth hv hvv Y t]

omit hv in
include horth hsum in
/-- A matrix commuting with every pin block is the block-diagonal image of its corners. -/
theorem eq_blockDiag_of_comm {x : Matrix κ κ ℂ} (hx : ∀ t, Q t * x = x * Q t) :
    x = blockDiag v (fun t => (v t)ᴴ * x * v t) := by
  change x = ∑ t, v t * ((v t)ᴴ * x * v t) * (v t)ᴴ
  have e : ∀ t, v t * ((v t)ᴴ * x * v t) * (v t)ᴴ = x * Q t := fun t => by
    calc v t * ((v t)ᴴ * x * v t) * (v t)ᴴ = (v t * (v t)ᴴ) * x * (v t * (v t)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = Q t * x * Q t := by rw [hvv t]
      _ = x * Q t := by rw [hx t, Matrix.mul_assoc, horth, ite_eq_left rfl]
  rw [Finset.sum_congr rfl fun t _ => e t, ← Matrix.mul_sum, hsum, Matrix.mul_one]

include horth in
theorem finrank_blockDiag_range :
    Module.finrank ℂ (LinearMap.range (blockDiag v)) = ∑ t, r t ^ 2 := by
  rw [LinearMap.finrank_range_of_inj (blockDiag_injective horth hv hvv), Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]

end Iso

variable (Q)

include hherm horth hsum in
/-- **The pin corners of the strand are full** (Lemmas 15.17 and 15.16): a subspace `𝒞` commuting with
the pin blocks, with `dim 𝒞 ≥ Σ_t c_t²` for the traces `Tr Q_t = c_t`, contains every corner `Q_t y Q_t`. -/
theorem corner_mem_of_finrank (𝒞 : Submodule ℂ (Matrix κ κ ℂ)) (hQ : ∀ t, ∀ x ∈ 𝒞, Q t * x = x * Q t)
    (c : T → ℕ) (htr : ∀ t, (Q t).trace = c t) (hdim : ∑ t, c t ^ 2 ≤ Module.finrank ℂ 𝒞) (t : T)
    (y : Matrix κ κ ℂ) : Q t * y * Q t ∈ 𝒞 := by
  choose r v hv hvv using fun t => SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection (Q t) (hherm t)
    (by rw [horth, ite_eq_left rfl])
  have hr : ∀ t, r t = c t := fun t => by
    have h1 : (Q t).trace = (r t : ℂ) := by
      rw [← hvv t, Matrix.trace_mul_comm, hv t, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast h1.symm.trans (htr t)
  have hle : 𝒞 ≤ LinearMap.range (blockDiag v) := fun x hx =>
    ⟨_, (eq_blockDiag_of_comm horth hsum hvv (fun t => hQ t x hx)).symm⟩
  have heq : 𝒞 = LinearMap.range (blockDiag v) := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [finrank_blockDiag_range horth hv hvv]
    simpa only [hr] using hdim
  rw [heq]
  refine ⟨Pi.single t ((v t)ᴴ * y * v t), ?_⟩
  change ∑ s, v s * (Pi.single t ((v t)ᴴ * y * v t) : (t : T) → Matrix (Fin (r t)) (Fin (r t)) ℂ) s * (v s)ᴴ =
    Q t * y * Q t
  rw [Finset.sum_eq_single t]
  · rw [Pi.single_eq_same, ← hvv t]
    simp only [Matrix.mul_assoc]
  · intro s _ hs
    rw [Pi.single_eq_of_ne hs, Matrix.mul_zero, Matrix.zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

include hherm horth hsum in
/-- **The central idempotents of the strand are sums of pin blocks** (Lemma 15.17): with full pin
corners, an idempotent commuting with `𝒞` cuts every pin block to the block or to zero. -/
theorem idem_mul_pin_of_central (𝒞 : Submodule ℂ (Matrix κ κ ℂ)) (hQ : ∀ t, ∀ x ∈ 𝒞, Q t * x = x * Q t)
    (c : T → ℕ) (htr : ∀ t, (Q t).trace = c t) (hdim : ∑ t, c t ^ 2 ≤ Module.finrank ℂ 𝒞)
    {z : Matrix κ κ ℂ} (hzc : ∀ x ∈ 𝒞, z * x = x * z) (hzz : z * z = z) (t : T) :
    z * Q t = Q t ∨ z * Q t = 0 := by
  obtain ⟨r, v, hv, hvv⟩ := SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection (Q t) (hherm t)
    (by rw [horth, ite_eq_left rfl])
  have hfull := corner_mem_of_finrank Q hherm horth hsum 𝒞 hQ c htr hdim t
  -- the corner of `z` commutes with every matrix of the corner
  set Z := vᴴ * z * v with hZ
  have hvQ : vᴴ * Q t = vᴴ := by rw [← hvv, ← Matrix.mul_assoc, hv, Matrix.one_mul]
  have hQv : Q t * v = v := by rw [← hvv, Matrix.mul_assoc, hv, Matrix.mul_one]
  have hcomm : ∀ X : Matrix (Fin r) (Fin r) ℂ, Commute X Z := by
    intro X
    have hm : Q t * (v * X * vᴴ) * Q t ∈ 𝒞 := hfull _
    have e : Q t * (v * X * vᴴ) * Q t = v * X * vᴴ := by
      rw [show Q t * (v * X * vᴴ) * Q t = (Q t * v) * X * (vᴴ * Q t) by simp only [Matrix.mul_assoc], hQv, hvQ]
    rw [e] at hm
    have h := hzc _ hm
    unfold Commute SemiconjBy
    calc X * Z = vᴴ * (v * X * vᴴ) * z * v := by
          rw [hZ]; simp only [← Matrix.mul_assoc]; rw [hv, Matrix.one_mul]
      _ = vᴴ * (z * (v * X * vᴴ)) * v := by rw [h]; simp only [Matrix.mul_assoc]
      _ = Z * X := by
          rw [hZ]; simp only [Matrix.mul_assoc]; rw [hv, Matrix.mul_one]
  obtain ⟨a, ha⟩ := mem_range_scalar_of_commute_single (M := Z) fun i j _ => (hcomm (single i j 1))
  -- `Q z Q = a Q`, and `z` commutes with `Q t`
  have hQ𝒞 : Q t ∈ 𝒞 := by
    have h := hfull 1
    rwa [Matrix.mul_one, horth, ite_eq_left rfl] at h
  have hzQ : z * Q t = Q t * z := hzc _ hQ𝒞
  have hcut : z * Q t = a • Q t := by
    calc z * Q t = Q t * z * Q t := by rw [Matrix.mul_assoc, hzQ, ← Matrix.mul_assoc, horth, ite_eq_left rfl]
      _ = v * Z * vᴴ := by rw [hZ, ← hvv]; simp only [Matrix.mul_assoc]
      _ = a • Q t := by
          rw [← ha, Matrix.scalar_apply, ← hvv, Matrix.mul_assoc, ← Matrix.smul_eq_diagonal_mul,
            Matrix.mul_smul]
  have hidem : (a * a) • Q t = a • Q t := by
    calc (a * a) • Q t = (z * Q t) * (z * Q t) := by
          rw [hcut, Matrix.smul_mul, Matrix.mul_smul, horth, ite_eq_left rfl, smul_smul]
      _ = z * Q t := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q t), ← hzQ, Matrix.mul_assoc, horth, ite_eq_left rfl,
            ← Matrix.mul_assoc, hzz]
      _ = a • Q t := hcut
  by_cases hQ0 : Q t = 0
  · right; rw [hQ0, Matrix.mul_zero]
  have ha2 : a * a = a := by
    have e : (a * a - a) • Q t = 0 := by rw [sub_smul, hidem, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right hQ0)
  have : a * (a - 1) = 0 := by rw [mul_sub, mul_one, ha2, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · right; rw [hcut, h0, zero_smul]
  · left; rw [hcut, sub_eq_zero.mp h1, one_smul]

end PinCorners

end SymPlGH.Evaluation.Odd.Selection
