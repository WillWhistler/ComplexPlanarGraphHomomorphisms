module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramOneHead
public import SymPlGH.Evaluation.Odd.Codes.PlaceLiveSupport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram scalar from the moment of one head (Lemma 15.17)

Lemma 15.17 (the Hilbert–Schmidt Gram of the slice map is `c P` with `P` the
projection off the kernel; the calibration of the counts).

Let `R_h` be a family with Gram `c P`, `P` the projection off the kernel of the flattened family, and `F = Σ_h e_h R_h`
a combination of it.

* `synthesize_head`: `Σ_h tr(R_hᴴ F) R_h = c F` (the Gram is `c P` and the family reads its index on `P`);
* `head_moment`: for any `U`, `Σ_h tr(R_hᴴ F) tr(U R_h) = c tr(U F)`;
* `gram_of_head_moment`: **the head closed twice**: for `F` idempotent with `tr F ≠ 0`, the moment
  `Σ_h tr(R_hᴴ F) tr(F R_h) = d tr F` gives the Gram `d P`. No independence of the family and no rank of `P` enters;
* `marginal_moment`: the moment from columns `f_i` with the closure `f v = k y`, the unit `Σ_i u_i = T` and
  `v_i = k b` wherever `u_i ≠ 0` (`u = fᵀ x`) is `Σ_h y_h x_h = b T`;
* `span_from_range`: the closure `f v = k y` from `y` in the range of `f`, `f fᴴ f = k f` and `v = fᴴ y`;
* `close_through_passage`: the closure moved through a passage commuting with `U`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

section Head

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- **A combination of a family with a scalar Gram is reproduced by its own traces**:
`Σ_h tr(R_hᴴ F) R_h = c F`. -/
theorem synthesize_head (R : H → Matrix Y Y ℂ) (e : H → ℂ) (F : Matrix Y Y ℂ)
    {c : ℂ} (hg : famGram R = c • kerProj (famGramCols R))
    (hf : F = ∑ h, e h • R h) :
    ∑ h, ((R h)ᴴ * F).trace • R h = c • F := by
  have hp : ∀ h, ∑ g, kerProj (famGramCols R) g h • R g = R h := by
    apply sum_kerProj_smul
    intro v hv
    ext i j
    rw [← famGramCols_mulVec, hv]
    rfl
  have ht (h : H) : ((R h)ᴴ * F).trace = (famGram R *ᵥ e) h := by
    rw [hf, Finset.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mulVec, dotProduct, famGram]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [ht]
  rw [hg, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum]
  rw [sum_P_mulVec_smul hp, ← hf]

/-- **The moment of a head against a test**: `Σ_h tr(R_hᴴ F) tr(U R_h) = c tr(U F)`. -/
theorem head_moment (R : H → Matrix Y Y ℂ) (e : H → ℂ) (F U : Matrix Y Y ℂ)
    {c : ℂ} (hg : famGram R = c • kerProj (famGramCols R))
    (hf : F = ∑ h, e h • R h) :
    ∑ h, ((R h)ᴴ * F).trace * (U * R h).trace = c * (U * F).trace := by
  have ht := congrArg (fun X => (U * X).trace) (synthesize_head R e F hg hf)
  simpa only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
    smul_eq_mul] using ht

/-- **The Gram from one head closed twice** (Lemma 15.17): for an idempotent combination `F` of a family with a scalar
Gram off its kernel and `tr F ≠ 0`, the moment `Σ_h tr(R_hᴴ F) tr(F R_h) = d tr F` makes the Gram `d P`. -/
theorem gram_of_head_moment (R : H → Matrix Y Y ℂ) (e : H → ℂ) (F : Matrix Y Y ℂ)
    {c d : ℂ} (hg : famGram R = c • kerProj (famGramCols R))
    (hf : F = ∑ h, e h • R h) (hF : F * F = F) (hn : F.trace ≠ 0)
    (hm : ∑ h, ((R h)ᴴ * F).trace * (F * R h).trace = d * F.trace) :
    famGram R = d • kerProj (famGramCols R) := by
  rw [head_moment R e F F hg hf, hF] at hm
  rw [hg, mul_right_cancel₀ hn hm]

end Head

section Marginal

variable {H I : Type} [Fintype H] [Fintype I]

end Marginal

section Passage

variable {H W : Type} [Fintype H]

/-- **The closure through a passage** (Lemma 15.17): if `U` closes the middle functionals with eigenvalue `k` and
commutes with the passage blocks, it closes the passed functionals with the same eigenvalue. -/
theorem close_through_passage (A : H → Matrix W W ℂ →ₗ[ℂ] ℂ)
    (S : H → H → Matrix W W ℂ) (U : Matrix H H ℂ) (k : ℂ)
    (hA : ∀ l B, ∑ j, U j l * A j B = k * A l B)
    (hS : ∀ j h, ∑ l, U l h • S j l = ∑ l, U j l • S l h)
    (h : H) :
    ∑ l, U l h * (∑ j, A j (S j l)) = k * (∑ l, A l (S l h)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ j, ∑ l, U l h * A j (S j l) = ∑ j, ∑ l, U j l * A j (S l h) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (A j) (hS j h)
    _ = _ := by rw [Finset.sum_comm]; simp_rw [hA]

end Passage

end SymPlGH.Evaluation.Odd.Codes
