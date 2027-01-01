module

public import SymPlGH.Paper.Section14StepsWeightReadout
public import SymPlGH.Paper.Section14StepsCompression

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readout of a weight absorbs its own colour (Section 14.6, Lemma 14.19, (W4) for `k_f`)

A family of forms `l_y` on a wire *absorbs* the passage `R` when `l_ŷ ∘ R_{ŷy} = [y = ŷ] l_y` (`Absorbs`, the
first condition of (14.readout)). By the criterion on matched vectors:

* `absorbs_of_matched` : the forms `ζ ↦ ⟨p_y, ζ⟩` of vectors `p_y` matched at `y` absorb;
* `absorbs_dual_of_matched` : on the dual wire, the forms given by vectors matched at `y` absorb;
* `absorbs_join` : products of absorbing forms on the wires of a string absorb on the string;
* `chainR_absorbs` : the readout `k_f` of a weight of the right side absorbs the right colour.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWireSystem

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsSquareRange SymPlGH.Paper.StepsFiveWire
open scoped ComplexConjugate Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X']
  [DecidableEq X']

/-- A family of forms absorbs a passage: `l_ŷ ∘ R_{ŷy} = [y = ŷ] l_y`. -/
def Absorbs (R : ι → ι → Matrix X X ℂ) (l : ι → X → ℂ) : Prop :=
  ∀ yh y, l yh ᵥ* R yh y = if y = yh then l y else 0

theorem row_of_matched {R : ι → ι → Matrix X X ℂ} (hR : PassageArray R) {p : X → ℂ} {x : ι}
    (hp : Matched R p x) (y : ι) : R x y *ᵥ p = if y = x then p else 0 := by
  have hx : R x x *ᵥ p = p := by rw [hp x, if_pos rfl]
  by_cases h : y = x
  · subst h; rw [hx, if_pos rfl]
  · rw [if_neg h, ← hx, mulVec_mulVec, hR.row, if_neg h, zero_mulVec]

theorem absorbs_of_matched {R : ι → ι → Matrix X X ℂ} (hR : PassageArray R) (p : ι → X → ℂ)
    (hp : ∀ y, Matched R (p y) y) : Absorbs R (fun y => star (p y)) := by
  intro yh y
  show star (p yh) ᵥ* R yh y = if y = yh then star (p y) else 0
  conv_lhs => rw [← hR.herm yh y]
  rw [← star_mulVec, row_of_matched hR (hp yh) y]
  split_ifs with h
  · subst h; rfl
  · simp

theorem absorbs_dual_of_matched {R : ι → ι → Matrix X X ℂ} (p : ι → X → ℂ) (hp : ∀ y, Matched R (p y) y) :
    Absorbs (fun yh y => (R y yh)ᵀ) p := by
  intro yh y
  rw [vecMul_transpose, hp yh y]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem absorbs_join {R₁ : ι → ι → Matrix X X ℂ} {R₂ : ι → ι → Matrix X' X' ℂ} {l₁ : ι → X → ℂ}
    {l₂ : ι → X' → ℂ} (h₁ : Absorbs R₁ l₁) (h₂ : Absorbs R₂ l₂) :
    Absorbs (stringPass R₁ R₂) (fun y p => l₁ y p.1 * l₂ y p.2) := by
  intro yh y
  funext ⟨μ, ζ⟩
  have e : ∀ y'', ∑ q : X × X', l₁ yh q.1 * l₂ yh q.2 * (R₁ y'' y ⊗ₖ R₂ yh y'') q (μ, ζ) =
      (l₁ yh ᵥ* R₁ y'' y) μ * (l₂ yh ᵥ* R₂ yh y'') ζ := fun y'' => by
    simp only [kronecker_apply, vecMul, dotProduct, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ζ' _ => Finset.sum_congr rfl fun μ' _ => ?_
    ring
  have lhs : ((fun p : X × X' => l₁ yh p.1 * l₂ yh p.2) ᵥ* stringPass R₁ R₂ yh y) (μ, ζ) =
      ∑ y'', (l₁ yh ᵥ* R₁ y'' y) μ * (l₂ yh ᵥ* R₂ yh y'') ζ := by
    rw [show ((fun p : X × X' => l₁ yh p.1 * l₂ yh p.2) ᵥ* stringPass R₁ R₂ yh y) (μ, ζ) =
      ∑ q : X × X', l₁ yh q.1 * l₂ yh q.2 * stringPass R₁ R₂ yh y q (μ, ζ) from rfl]
    simp only [stringPass, Matrix.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y'' _ => e y''
  rw [lhs, Finset.sum_eq_single yh (fun y'' _ hne => by rw [h₂ yh y'', if_neg hne]; simp) (by simp),
    h₂ yh yh, if_pos rfl, h₁ yh y]
  split_ifs with h
  · subst h; rfl
  · simp

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl] {C : Matrix ι ι ℂ} (Q : SquareClasses C Cl)

/-- **`k_f` absorbs the right colour**: its factors are given by the vectors `q_y`, matched at `y` for every
`𝕎^{(e)}`, and by forms that absorb on the top. -/
theorem chainR_absorbs {top : WireType ι} (ψ : ι → top.X → ℂ) :
    ∀ (k : ℕ) (e : ℤ), (∀ i < k, ∀ y, Matched (Q.Rsq (e + 2 * i)) (phiR Q y) y) → Absorbs top.R ψ →
      Absorbs (chainR Q e k top).R (chainFormR Q (phiR Q) ψ e k)
  | 0, e, _, htop => htop
  | k + 1, e, hW, htop => by
    have h0 : ∀ y, Matched (Q.Rsq e) (phiR Q y) y := fun y => by
      have := hW 0 (Nat.succ_pos k) y
      simpa using this
    have ih := chainR_absorbs ψ k (e + 2) (fun i hi y => by
      have := hW (i + 1) (Nat.succ_lt_succ hi) y
      rw [show e + 2 + 2 * (i : ℤ) = e + 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring]
      exact this) htop
    exact absorbs_join (absorbs_dual_of_matched (R := Q.Rsq e) (phiR Q) h0) ih

/-- The left colour slides past `J^*`: `P^{(a,1)}_{zx} J^* = J^* P_{zx}[𝕄̂]`, from (14.Jleft). -/
theorem adj_slide {r : ℕ} {J : Matrix (Fin r) ι ℂ} {PY Pz : Matrix ι ι ℂ} {Pm : Matrix (Fin r) (Fin r) ℂ}
    (hPH : PYᴴ = PY) (hPI : PY * PY = PY) (hJ : Jᴴ * J = PY) (hzH : Pzᴴ = Pz) (hmH : Pmᴴ = Pm)
    (hcomm : PY * Pz = Pz * PY) (hleft : Pm * J = J * (PY * Pz * PY)) : Pz * Jᴴ = Jᴴ * Pm := by
  have hJP := SymPlGH.Paper.StepsCompression.J_mul_P hPH hPI hJ
  have h1 : PY * Jᴴ = Jᴴ := by
    have := congrArg conjTranspose hJP
    rwa [conjTranspose_mul, hPH] at this
  have h2 := congrArg conjTranspose hleft
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, hmH, hPH, hzH] at h2
  rw [h2, show PY * (Pz * PY) * Jᴴ = PY * Pz * (PY * Jᴴ) by simp only [Matrix.mul_assoc], h1, hcomm,
    Matrix.mul_assoc, h1]

end SymPlGH.Paper.StepsWireSystem
