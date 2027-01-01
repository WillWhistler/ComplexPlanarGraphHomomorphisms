module

public import SymPlGH.Paper.Section14StepsWeightMatrices
public import SymPlGH.Paper.Section14StepsDisplacementChannel

/-!
# The displacement wire of a weight (Section 14.6, Lemma 14.18, the parts `The matrices of the weight' and
`The matrix A')

For a nonzero weight `f` of the right side and Hadamard matrices `A = C^{∘a}`, `B = C^{∘b}`, the family
`G_y = V_y / √n_f` (`weightFamily`) is unital, preserves the trace and fixes `𝟙𝟙^*`: the channel
`Φ(X) = n_f⁻¹ ∑_y V_y X V_y^*` of the proof. The matrix of the criterion on parts of this family, with
`v_y = f_y / √n_f`, is `n_f⁻¹ ∑_y conj(f_y) V_y`, with the entries `(n / n_f) |T(x, z)|² ≥ 0`; it vanishes
exactly where `T` does, hence only where every `V_y` does.

* `weightFamily_tp`, `weightFamily_unital`, `weightFamily_ones`: the channel identities.
* `weight_critMat_nonneg`, `weight_critMat_vanish`: the hypotheses of the criterion on parts.
* `exists_weight_displacementWire` (the part `The matrix A'): at finite type, `W 𝒜` is a displacement wire
  `𝕄_f` of the left side which contains every `V_y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWeight

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsCommutant
open scoped ComplexConjugate ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "nn" => (Fintype.card ι : ℂ)

variable (A B : Matrix ι ι ℂ) (f : ι → ℂ)

/-- `n_f = ∑_y |f_y|²` as a real number. -/
def nfR : ℝ := ∑ y, Complex.normSq (f y)

theorem nf_eq : nf f = (nfR f : ℂ) := by
  simp only [nf, nfR, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_comm, Complex.mul_conj]

theorem nfR_pos (hf : f ≠ 0) : 0 < nfR f := by
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hf
  exact lt_of_lt_of_le (Complex.normSq_pos.mpr hy)
    (Finset.single_le_sum (fun y _ => Complex.normSq_nonneg (f y)) (Finset.mem_univ y))

/-- `√n_f`. -/
def snf : ℂ := ((Real.sqrt (nfR f) : ℝ) : ℂ)

theorem snf_mul_snf : snf f * snf f = nf f := by
  rw [snf, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (show 0 ≤ nfR f from Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _), nf_eq]

theorem conj_snf : conj (snf f) = snf f := Complex.conj_ofReal _

theorem snf_ne_zero (hf : f ≠ 0) : snf f ≠ 0 := by
  rw [snf, Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr (nfR_pos f hf)).ne'

/-- **The Kraus family of the channel of a weight**, `G_y = V_y / √n_f`. -/
def weightFamily (y : ι) : Matrix ι ι ℂ := (snf f)⁻¹ • Vm A B f y

/-- The values `v_y = f_y / √n_f`. -/
def weightValues (y : ι) : ℂ := (snf f)⁻¹ * f y

variable {A B f}

theorem inv_snf_sq (hf : f ≠ 0) : (snf f)⁻¹ * (snf f)⁻¹ = (nf f)⁻¹ := by
  rw [← mul_inv, snf_mul_snf]

theorem nf_ne_zero (hf : f ≠ 0) : nf f ≠ 0 := by
  rw [nf_eq, Complex.ofReal_ne_zero]; exact (nfR_pos f hf).ne'

theorem weightFamily_conjTranspose (y : ι) : (weightFamily A B f y)ᴴ = (snf f)⁻¹ • (Vm A B f y)ᴴ := by
  rw [weightFamily, conjTranspose_smul, star_inv₀]
  rw [show star (snf f) = snf f from conj_snf f]

theorem weightFamily_tp (hA : A.IsHadamard) (hB : B.IsHadamard) (hf : f ≠ 0) :
    ∑ y, (weightFamily A B f y)ᴴ * weightFamily A B f y = 1 := by
  have e : ∀ y, (weightFamily A B f y)ᴴ * weightFamily A B f y =
      ((snf f)⁻¹ * (snf f)⁻¹) • ((Vm A B f y)ᴴ * Vm A B f y) := fun y => by
    rw [weightFamily_conjTranspose, weightFamily, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [e, ← Finset.smul_sum, sum_adj_mul_Vm f hA hB, inv_snf_sq hf, smul_smul,
    inv_mul_cancel₀ (nf_ne_zero hf), one_smul]

theorem weightFamily_unital (hA : A.IsHadamard) (hB : B.IsHadamard) (hf : f ≠ 0) :
    ∑ y, weightFamily A B f y * (weightFamily A B f y)ᴴ = 1 := by
  have e : ∀ y, weightFamily A B f y * (weightFamily A B f y)ᴴ =
      ((snf f)⁻¹ * (snf f)⁻¹) • (Vm A B f y * (Vm A B f y)ᴴ) := fun y => by
    rw [weightFamily_conjTranspose, weightFamily, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [e, ← Finset.smul_sum, sum_Vm_mul_adj f hA hB, inv_snf_sq hf, smul_smul,
    inv_mul_cancel₀ (nf_ne_zero hf), one_smul]

theorem mul_ones_mul (M N : Matrix ι ι ℂ) (x x' : ι) :
    (M * (ones : Matrix ι ι ℂ) * Nᴴ) x x' = (M *ᵥ fun _ => (1 : ℂ)) x * conj ((N *ᵥ fun _ => (1 : ℂ)) x') := by
  simp only [Matrix.mul_apply, ones, Matrix.of_apply, mul_one, mulVec, dotProduct, map_sum, Finset.sum_mul,
    Finset.mul_sum, conjTranspose_apply]
  rfl

theorem weightFamily_ones (hA : A.IsHadamard) (hB : B.IsHadamard) (hf : f ≠ 0) :
    kraus (weightFamily A B f) ones = ones := by
  ext x x'
  simp only [kraus, Matrix.sum_apply, mul_ones_mul, weightFamily, smul_mulVec, Vm_mulVec_one f hA hB,
    Pi.smul_apply, smul_eq_mul, mul_one, map_mul, map_inv₀, conj_snf]
  have : ∑ y, (snf f)⁻¹ * f y * ((snf f)⁻¹ * conj (f y)) = (nf f)⁻¹ * nf f := by
    nth_rewrite 2 [nf]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← inv_snf_sq hf]; ring
  rw [this, inv_mul_cancel₀ (nf_ne_zero hf)]
  simp [ones]

theorem weightFamily_adj_mulVec_one (hA : A.IsHadamard) (hB : B.IsHadamard) (y : ι) :
    (weightFamily A B f y)ᴴ *ᵥ (fun _ => (1 : ℂ)) = conj (weightValues f y) • fun _ => (1 : ℂ) := by
  rw [weightFamily_conjTranspose, smul_mulVec, Vm_adj_mulVec_one f hA hB, smul_smul, weightValues, map_mul,
    map_inv₀, conj_snf]

theorem weight_critMat_apply (hf : f ≠ 0) (x z : ι) :
    critMat (weightFamily A B f) (weightValues f) x z =
      (((nfR f)⁻¹ * Fintype.card ι * Complex.normSq (Tm A B f x z) : ℝ) : ℂ) := by
  have e : critMat (weightFamily A B f) (weightValues f) = (nf f)⁻¹ • ∑ y, conj (f y) • Vm A B f y := by
    simp only [critMat, weightFamily, weightValues, map_mul, map_inv₀, conj_snf, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← inv_snf_sq hf]; ring_nf
  rw [e, Matrix.smul_apply, crit_apply, smul_eq_mul, nf_eq, mul_comm (conj _), Complex.mul_conj]
  push_cast; ring

/-- **The entries of the matrix of the criterion are nonnegative.** -/
theorem weight_critMat_nonneg (hf : f ≠ 0) (x z : ι) :
    0 ≤ critMat (weightFamily A B f) (weightValues f) x z := by
  rw [weight_critMat_apply hf]
  exact Complex.zero_le_real.mpr (mul_nonneg (mul_nonneg (inv_nonneg.mpr (nfR_pos f hf).le)
    (Nat.cast_nonneg _)) (Complex.normSq_nonneg _))

/-- **It vanishes only where every `V_y` does**: it vanishes exactly where `T` does. -/
theorem weight_critMat_vanish (hf : f ≠ 0) (x z : ι)
    (h : critMat (weightFamily A B f) (weightValues f) x z = 0) (y : ι) : weightFamily A B f y x z = 0 := by
  rw [weight_critMat_apply hf, Complex.ofReal_eq_zero] at h
  have hT : Tm A B f x z = 0 := by
    have hn : (Fintype.card ι : ℝ) ≠ 0 := by
      have : Nonempty ι := ⟨x⟩
      exact_mod_cast Fintype.card_ne_zero
    rcases mul_eq_zero.mp h with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 (inv_ne_zero (nfR_pos f hf).ne')
      · exact absurd h2 hn
    · exact Complex.normSq_eq_zero.mp h1
  simp [weightFamily, Vm_apply, hT]

variable {r d : ℕ} [NeZero r] (S : SideAlgebra ι r d)

/-- **The displacement wire of a weight** (the part `The matrix A'): at finite type the unitary of a normal
form of the channel of the weight gives a displacement wire `𝕄_f = W 𝒜` that contains every `V_y`. -/
theorem exists_weight_displacementWire (hA : A.IsHadamard) (hB : B.IsHadamard) (hf : f ≠ 0)
    (finite : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi (weightFamily A B f)))
    (hleast : ∀ Y ∈ comm {X | psi (weightFamily A B f) X = X}, ∃ c, Y = comb S c)
    (hleastE : ∀ Y ∈ comm {X | psi (fun p => (compFamily S (weightFamily A B f) p)ᴴ) X = X},
      ∃ c, Y = comb S c) :
    ∃ M : DisplacementWire S,
      (∀ X, kraus (weightFamily A B f) X = ∑ k : Cls S {X | psi (weightFamily A B f) X = X},
        M.W * Ep S {X | psi (weightFamily A B f) X = X} k * X *
          Ep S {X | psi (weightFamily A B f) X = X} k * M.Wᴴ) ∧
      ∀ y, Vm A B f y ∈ Submodule.span ℂ (Set.range fun g => M.W * S.E g) := by
  obtain ⟨M, hform, -, hmem⟩ := exists_displacementWire S (weightFamily A B f) (weightFamily_tp hA hB hf)
    (weightFamily_unital hA hB hf) finite (weightFamily_ones hA hB hf) hleast hleastE (weightValues f)
    (weightFamily_adj_mulVec_one hA hB) (weight_critMat_nonneg hf) (weight_critMat_vanish hf)
  refine ⟨M, hform, fun y => ?_⟩
  have e : Vm A B f y = snf f • weightFamily A B f y := by
    rw [weightFamily, smul_smul, mul_inv_cancel₀ (snf_ne_zero f hf), one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (hmem y)

end SymPlGH.Paper.StepsWeight
