module

public import SymPlGH.Paper.Section14StepsWeightMatrices
public import SymPlGH.Paper.Section14StepsDisplacementRuns

/-!
# The conjugate matrices of a weight are copied by the passage of the right colour (Section 14.6,
Lemma 14.18, the part `The matched vectors', (14.copied))

With `κ_{ŷy}(X) = ∑_{y'} P'^{(a)}_{y'y} X P'^{(b)}_{y'ŷ}` the array of Step 4 formed with the exponents `a, b`
(`kap C a b`):

* `conjVm_eq`: `conj V_y = ∑_{y'} conj(f_{y'}) n⁻¹ σ^{aa}_{yy'} σ^{bb *}_{yy'}`;
* `kap_rankOne`: `κ_{ŷy}(σ^{aa}_{yy'} σ^{bb *}_{yy'}) = [ŷ = y] σ^{aa}_{yy'} σ^{bb *}_{yy'}`, by the
  orthonormality of the vectors `n^{-1/2} σ^{uu}_{yy'}` in `y'` for fixed `y` and in `y` for fixed `y'`;
* `kap_conjVm` (**(14.copied)**): `κ_{ŷy}(conj V_y) = [ŷ = y] conj V_y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWeight

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsOtherColour
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "nn" => (Fintype.card ι : ℂ)

variable {C : Matrix ι ι ℂ} {a b : ℤ}

/-- The rank-one matrix `σ^{aa}_{yy'} σ^{bb *}_{yy'}`. -/
def sigRankOne (C : Matrix ι ι ℂ) (a b : ℤ) (y y' : ι) : Matrix ι ι ℂ :=
  vecMulVec (fun x => sig C a a y y' x) (star fun z => sig C b b y y' z)

theorem Pp_eq (u : ℤ) (y'' y : ι) :
    Pp C u u y'' y = vecMulVec (fun x => sig C u u y y'' x) (nn⁻¹ • star fun z => sig C u u y y'' z) := by
  ext x z
  simp [Pp, vecMulVec_apply]
  ring

theorem vmv3 (u v w x p q : ι → ℂ) :
    vecMulVec u v * vecMulVec w x * vecMulVec p q = vecMulVec u (((v ⬝ᵥ w) * (x ⬝ᵥ p)) • q) := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, smul_dotProduct, smul_eq_mul]

theorem dot_sig_a (hA : (pw C a).IsHadamard) (y y'' y' : ι) :
    (nn⁻¹ • star fun z => sig C a a y y'' z) ⬝ᵥ (fun x => sig C a a y y' x) = if y'' = y' then 1 else 0 := by
  have e : (star fun z => sig C a a y y'' z) ⬝ᵥ (fun x => sig C a a y y' x) =
      ∑ x, conj (pw C a x y') * pw C a x y'' := by
    simp only [dotProduct, Pi.star_apply, sig]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := had_abs hA x y
    simp only [star_mul', Complex.star_def, Complex.conj_conj]
    linear_combination (conj (pw C a x y') * pw C a x y'') * this
  rw [smul_dotProduct, e, had_col hA, smul_eq_mul]
  by_cases h : y'' = y'
  · subst h
    rw [if_pos rfl, if_pos rfl]
    exact inv_mul_cancel₀ (card_ne_zero_of_had y)
  · rw [if_neg (Ne.symm h), if_neg h, mul_zero]

theorem dot_sig_b (hB : (pw C b).IsHadamard) (y yh y' : ι) :
    (star fun z => sig C b b y y' z) ⬝ᵥ (fun x => sig C b b yh y' x) = if y = yh then nn else 0 := by
  have e : (star fun z => sig C b b y y' z) ⬝ᵥ (fun x => sig C b b yh y' x) =
      ∑ x, conj (pw C b x y) * pw C b x yh := by
    simp only [dotProduct, Pi.star_apply, sig]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := had_abs hB x y'
    simp only [star_mul', Complex.star_def, Complex.conj_conj]
    linear_combination (conj (pw C b x y) * pw C b x yh) * this
  rw [e, had_col hB]

/-- **`κ_{ŷy}` copies the rank-one matrix** `σ^{aa}_{yy'} σ^{bb *}_{yy'}`. -/
theorem kap_rankOne (hA : (pw C a).IsHadamard) (hB : (pw C b).IsHadamard) (yh y y' : ι) :
    kap C a b yh y (sigRankOne C a b y y') = if yh = y then sigRankOne C a b y y' else 0 := by
  simp only [kap, sigRankOne, Pp_eq, vmv3, dot_sig_a hA]
  rw [Finset.sum_eq_single y' (fun y'' _ h => by rw [if_neg h, zero_mul, zero_smul]; simp) (by simp)]
  rw [if_pos rfl, one_mul, dot_sig_b hB]
  by_cases h : yh = y
  · subst h
    rw [if_pos rfl, if_pos rfl, smul_smul, mul_inv_cancel₀ (card_ne_zero_of_had yh), one_smul]
  · rw [if_neg (Ne.symm h), if_neg h, zero_smul]
    ext; simp [vecMulVec_apply]

/-- `conj V_y = ∑_{y'} conj(f_{y'}) n⁻¹ σ^{aa}_{yy'} σ^{bb *}_{yy'}`. -/
theorem conjVm_eq (hA : (pw C a).IsHadamard) (f : ι → ℂ) (y : ι) :
    (Vm (pw C a) (pw C b) f y).map conj = ∑ y', (nn⁻¹ * conj (f y')) • sigRankOne C a b y y' := by
  ext x z
  simp only [Matrix.map_apply, Vm_apply, Tm_apply, Matrix.sum_apply, Matrix.smul_apply, sigRankOne,
    vecMulVec_apply, Pi.star_apply, sig, smul_eq_mul, map_mul, map_inv₀, map_sum, Complex.conj_natCast,
    Complex.conj_conj, star_mul', Complex.star_def]
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y' _ => by ring

/-- **(14.copied)**: `κ_{ŷy}(conj V_y) = [ŷ = y] conj V_y`. -/
theorem kap_conjVm (hA : (pw C a).IsHadamard) (hB : (pw C b).IsHadamard) (f : ι → ℂ) (yh y : ι) :
    kap C a b yh y ((Vm (pw C a) (pw C b) f y).map conj) =
      if yh = y then (Vm (pw C a) (pw C b) f y).map conj else 0 := by
  rw [conjVm_eq hA, SymPlGH.Paper.StepsDisplacementRuns.kap_sum]
  simp only [SymPlGH.Paper.StepsDisplacementRuns.kap_smul, kap_rankOne hA hB]
  split_ifs <;> simp

end SymPlGH.Paper.StepsWeight
