module

public import SymPlGH.Paper.Section14StepsBaseVector

/-!
# The readout of (B2): the diagonal on the dual displacement wire (Section 14.6, Step 4)

The dual of a displacement wire `𝕄 = W 𝒜` is `𝕄^* = W^* 𝒜` (`dual`), again a displacement wire. Its readout of
(B2) is the diagonal `k_x(Z) = Z(x, x)` (`diagReadout`).

* `diagReadout_own`: it absorbs its own colour, `k_z(P_{zx}[𝕄^*] Z) = [z = x] k_x(Z)` (the criterion on matched
  vectors, read off (14.chart));
* `kap_diag_apply`: it lets the other colour slide, by (14.kdiag) with adjoints: the diagonal of `κ^{(e)}_{ŷy}(X)` is
  `P'^{(e)}_{ŷy}` applied to the diagonal of `X`, for every matrix `X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsReadout

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsOtherColour
  SymPlGH.Paper.StepsDisplacementRuns SymPlGH.Paper.StepsBaseVector
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}
  (M : DisplacementWire A)

/-- **The dual displacement wire** `𝕄^* = W^* 𝒜`. -/
def dual : DisplacementWire A where
  W := M.Wᴴ
  unitary := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp M.unitary
  fixOne := by
    have WW : M.Wᴴ * M.W = 1 := mul_eq_one_comm.mp M.unitary
    have h := congrArg (fun v => M.Wᴴ *ᵥ v) M.fixOne
    simp only [mulVec_mulVec, WW, one_mulVec] at h
    exact h.symm
  τ := M.τ⁻¹
  parts := fun x a h => by
    rw [conjTranspose_apply]
    have : A.part a ≠ M.τ (A.part x) := fun e => h (by rw [e]; simp)
    rw [M.parts a x this, star_zero]
  π := M.π⁻¹
  conjE := fun g => by
    have WW : M.Wᴴ * M.W = 1 := mul_eq_one_comm.mp M.unitary
    have h := M.conjE (M.π⁻¹ g)
    rw [show M.π (M.π⁻¹ g) = g by simp] at h
    rw [conjTranspose_conjTranspose, ← h]
    simp only [← Matrix.mul_assoc, WW, Matrix.one_mul]
    rw [Matrix.mul_assoc, WW, Matrix.mul_one]

/-- **The diagonal readout** `k_x(Z) = Z(x, x)` on a displacement wire. -/
def diagReadout (N : DisplacementWire A) (x : ι) (c : Fin r → ℂ) : ℂ := elt N c x x

/-- **The diagonal absorbs its own colour**: `k_z(P_{zx} Z) = [z = x] k_x(Z)`. -/
theorem diagReadout_own (N : DisplacementWire A) (z x : ι) (c : Fin r → ℂ) :
    diagReadout N z (StepsDisplacement.pass N z x *ᵥ c) = if z = x then diagReadout N x c else 0 := by
  rw [diagReadout, pass_apply_col]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Three finite sums in the reverse order. -/
theorem sum3_rev' {α β γ' N : Type} [Fintype α] [Fintype β] [Fintype γ'] [AddCommMonoid N]
    (f : α → β → γ' → N) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc _ = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **The other colour slides past the diagonal**: the diagonal of `κ^{(e)}_{ŷy}(X)` is `P'^{(e)}_{ŷy}` applied to
the diagonal of `X`. -/
theorem kap_diag_apply {C : Matrix ι ι ℂ} {e : ℤ} (hE : (pw C e).IsHadamard) (yh y : ι) (X : Matrix ι ι ℂ) :
    (fun z => kap C e e yh y X z z) = Pp C e e yh y *ᵥ fun w => X w w := by
  funext z
  set P := pw C e with hP
  have hn := card_ne_zero_of_had (ι := ι) z
  have inner : ∀ a b, ∑ y', ((Fintype.card ι : ℂ)⁻¹ * (P z y * conj (P z y')) * conj (P a y * conj (P a y'))) *
      ((Fintype.card ι : ℂ)⁻¹ * (P b yh * conj (P b y')) * conj (P z yh * conj (P z y'))) =
      if a = b then (Fintype.card ι : ℂ)⁻¹ * P z y * conj (P a y) * P a yh * conj (P z yh) else 0 := by
    intro a b
    have hr := had_row hE a b
    have e : ∀ y', ((Fintype.card ι : ℂ)⁻¹ * (P z y * conj (P z y')) * conj (P a y * conj (P a y'))) *
        ((Fintype.card ι : ℂ)⁻¹ * (P b yh * conj (P b y')) * conj (P z yh * conj (P z y'))) =
        ((Fintype.card ι : ℂ)⁻¹ * (Fintype.card ι : ℂ)⁻¹ * (P z y * conj (P a y) * P b yh * conj (P z yh))) *
          (P a y' * conj (P b y')) := fun y' => by
      have := had_abs hE z y'
      simp only [map_mul, Complex.conj_conj]
      linear_combination ((Fintype.card ι : ℂ)⁻¹ * (Fintype.card ι : ℂ)⁻¹ *
        (P z y * conj (P a y) * P b yh * conj (P z yh)) * (P a y' * conj (P b y'))) * this
    rw [Finset.sum_congr rfl fun y' _ => e y', ← Finset.mul_sum, hr]
    split_ifs with h
    · subst h; field_simp
    · simp
  calc kap C e e yh y X z z
      = ∑ a, ∑ b, X a b * ∑ y', ((Fintype.card ι : ℂ)⁻¹ * (P z y * conj (P z y')) * conj (P a y * conj (P a y'))) *
          ((Fintype.card ι : ℂ)⁻¹ * (P b yh * conj (P b y')) * conj (P z yh * conj (P z y'))) := by
        simp only [kap, Matrix.sum_apply, Matrix.mul_apply, Pp, sig, Matrix.of_apply, Finset.sum_mul,
          Finset.mul_sum, ← hP]
        rw [sum3_rev']
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, X a a * ((Fintype.card ι : ℂ)⁻¹ * P z y * conj (P a y) * P a yh * conj (P z yh)) := by
        simp only [inner, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
        simp only [mulVec, dotProduct, Pp, sig, Matrix.of_apply, ← hP, map_mul, Complex.conj_conj]
        exact Finset.sum_congr rfl fun _ _ => by ring

end SymPlGH.Paper.StepsReadout
