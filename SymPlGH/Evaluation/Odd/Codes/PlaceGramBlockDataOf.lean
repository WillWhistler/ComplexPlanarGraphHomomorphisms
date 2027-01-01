module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBlockData
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBlockScalars
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramClosureMiddle

/-!
# The data of the block count from the centre corner (Lemma 15.17)

See Lemma 15.17.

`BlockCountData.ofCentre` assembles `BlockCountData R F b` from:
* the first marginal `σ_z = Σ_h f_(h z) R_h` of a multiplicative centre action `σ`;
* an orthonormal basis `w` of the corner `e·Z` (`Σ_x w_x w_xᴴ = L(e)`), the closing columns `g = f w`;
* the closure through the first passage: passed slices `R_h = Σ_l Q_l (S_(l h) ⊗ 1)`, `g gᴴ` commuting with the
  passage, the middle identity, `F` self-adjoint and `k` real (`closure_of_rowMoment'` with
  `rowMoment_of_middle`);
* the count family of the block points `p_a = e z_a` (central idempotents under `e`), on which the conjugate trace
  vector `ᾱ` acts by scalars, with `σ(e) = F`, and the block count.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {H : Type} [Fintype H] [DecidableEq H] {X : Type} [Fintype X] [DecidableEq X]

/-- **The closure of the head traces from the row identity**, for columns that need not act self-adjointly:
`Σ_g (g gᴴ)_(g h) tr(F R_g) = k tr(F R_h)` with `F` self-adjoint and `k` real gives
`Σ_x g_(h x) tr(A_xᴴ F) = k tr(R_hᴴ F)`. -/
theorem closure_of_rowMoment' {Y : Type} [Fintype Y] [DecidableEq Y] (R : H → Matrix Y Y ℂ) (F : Matrix Y Y ℂ)
    (g : Matrix H X ℂ) {k : ℂ} (hkr : star k = k) (hF : Fᴴ = F)
    (hx : ∀ h, ∑ l, (g * gᴴ) l h * (F * R l).trace = k * (F * R h).trace) :
    ∀ h, ∑ x, g h x * ((colAct R g x)ᴴ * F).trace = k * ((R h)ᴴ * F).trace := by
  have hy : ∀ h, ((R h)ᴴ * F).trace = star ((F * R h).trace) := by
    intro h; rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hF]
  have hv : ∀ x, ((colAct R g x)ᴴ * F).trace = ∑ l, star (g l x) * star ((F * R l).trace) := by
    intro x
    rw [conjTranspose_colAct, Matrix.sum_mul, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hy l]
  intro h
  have e1 := congrArg star (hx h)
  simp only [star_sum, star_mul', hkr, Matrix.mul_apply, Matrix.conjTranspose_apply, star_star] at e1
  rw [hy h, ← e1]
  simp only [hv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => ?_
  ring

variable {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] {Z : FrobCode}

end SymPlGH.Evaluation.Odd.Codes
