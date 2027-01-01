module

public import SymPlGH.Paper.Section15CutsLiftIntertwiner

/-!
# Lemma 15.72(iii): the restriction (11e) of the lists of the family to its numberings

Let `H` carry the slotwise product `M : H ⊗ H → H` of the lists of a family of codes, with the projection `P` onto the
numberings (the regular projection, Lemma 13.19), `P` hermitian and carried unchanged across the product on either
factor, `M (P ⊗ 1) = P M = M (1 ⊗ P)`; let `ι` be an isometry onto `P` (a resolution of the regular frame), so that
the algebra `𝒩` of numberings is `Fin k` with the product `ι^* (P M) (ι ⊗ ι)` and the unit `ι^* P η`; and let `Φ`
be a unitary identification of `H` with a realised wire `L`. On `L` the product is `m = Φ^* M (Φ ⊗ Φ)`, with the unit
`e = Φ^* η`. The restriction (11e) is the extension by zero `ρ = Φ^* ι : 𝒩 → L`.

* `kron_mul_insL`, `kron_mul_insR`: `(A ⊗ B)(|u⟩ ⊗ 1) = (|A u⟩ ⊗ 1) B` and on the other side;
* `wholeMul`, `restrictNum`, `restrictProj`: `m`, `ρ` and the projection `Φ^* P Φ` onto the numberings on `L`;
* `restrictNum_mul`: **`ρ` is multiplicative**, `m (ρ ⊗ ρ) = ρ μ_𝒩`;
* `restrictNum_unit`: **`ρ` carries the unit of `𝒩` to the numbering projection cut of the unit**, `ρ 1_𝒩 = (Φ^* P Φ) e`;
* `restrictNum_isometry`, `restrictNum_range`: `ρ^* ρ = 1`, `ρ ρ^* = Φ^* P Φ`;
* `restrictProj_actions`: **the two actions of the numbering projection agree**: `L_{Pe} = Φ^* P Φ = R_{Pe}`;
* `restrictNum_central`: **`ρ` carries the centre of `𝒩` into the centre**: for `z` central in `𝒩`,
  `L_{ρ z} = R_{ρ z}` on `L`.

Paper: Lemma 15.60 (the restriction to the numberings); Lemma 15.67 (the lists of the family); Lemma 15.72(iii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Restriction

variable {H L : Type} [Fintype H] [DecidableEq H] [Fintype L] [DecidableEq L]

theorem kron_mul_insL {A' A V' V : Type} [Fintype A'] [DecidableEq A'] [Fintype V'] [DecidableEq V'] [Fintype A]
    [DecidableEq A] [Fintype V] [DecidableEq V] (Am : Matrix A' A ℂ) (Bm : Matrix V' V ℂ) (u : A → ℂ) :
    (Am ⊗ₖ Bm) * insL (V := V) u = insL (V := V') (Am *ᵥ u) * Bm := by
  ext ⟨a, v'⟩ x
  simp only [insL, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ite_mul, zero_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem kron_mul_insR {A' A V' V : Type} [Fintype A'] [DecidableEq A'] [Fintype V'] [DecidableEq V'] [Fintype A]
    [DecidableEq A] [Fintype V] [DecidableEq V] (Bm : Matrix V' V ℂ) (Am : Matrix A' A ℂ) (u : A → ℂ) :
    (Bm ⊗ₖ Am) * insR (V := V) u = insR (V := V') (Am *ᵥ u) * Bm := by
  ext ⟨v', a⟩ x
  simp only [insR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.of_apply,
    Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ite_mul, zero_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable (Mf : Matrix H (H × H) ℂ) (Pm : Matrix H H ℂ) {k : ℕ} (ι : Matrix H (Fin k) ℂ) (Φ : Matrix H L ℂ)

/-- **The product of the lists on the realised wire**: `m = Φ^* M (Φ ⊗ Φ)`. -/
def wholeMul : Matrix L (L × L) ℂ := Φᴴ * Mf * (Φ ⊗ₖ Φ)

/-- **The restriction (11e)**: the numberings extended by zero, `ρ = Φ^* ι`. -/
def restrictNum : Matrix L (Fin k) ℂ := Φᴴ * ι

/-- **The projection onto the numberings on the realised wire**: `Φ^* P Φ`. -/
def restrictProj : Matrix L L ℂ := Φᴴ * Pm * Φ

variable {Mf Pm ι Φ}

theorem restrictProj_idem_of_iota (hι : ιᴴ * ι = 1) (hr : ι * ιᴴ = Pm) : Pm * Pm = Pm := by
  rw [← hr, Matrix.mul_assoc, ← Matrix.mul_assoc ιᴴ, hι, Matrix.one_mul]

theorem proj_mul_iota (hι : ιᴴ * ι = 1) (hr : ι * ιᴴ = Pm) : Pm * ι = ι := by
  rw [← hr, Matrix.mul_assoc, hι, Matrix.mul_one]

theorem iota_adj_mul_proj (hι : ιᴴ * ι = 1) (hr : ι * ιᴴ = Pm) : ιᴴ * Pm = ιᴴ := by
  rw [← hr, ← Matrix.mul_assoc, hι, Matrix.one_mul]

/-- `M (|P v⟩ ⊗ 1) = P M (|v⟩ ⊗ 1)`. -/
theorem mul_insL_projVec (hPl : Mf * (Pm ⊗ₖ (1 : Matrix H H ℂ)) = Pm * Mf) (v : H → ℂ) :
    Mf * insL (V := H) (Pm *ᵥ v) = Pm * (Mf * insL (V := H) v) := by
  rw [← Matrix.mul_one (insL (V := H) (Pm *ᵥ v)), ← kron_mul_insL, ← Matrix.mul_assoc, hPl, Matrix.mul_assoc]

/-- `M (1 ⊗ |P v⟩) = P M (1 ⊗ |v⟩)`. -/
theorem mul_insR_projVec (hPr : Mf * ((1 : Matrix H H ℂ) ⊗ₖ Pm) = Pm * Mf) (v : H → ℂ) :
    Mf * insR (V := H) (Pm *ᵥ v) = Pm * (Mf * insR (V := H) v) := by
  rw [← Matrix.mul_one (insR (V := H) (Pm *ᵥ v)), ← kron_mul_insR, ← Matrix.mul_assoc, hPr, Matrix.mul_assoc]

/-- `M (|v⟩ ⊗ 1) P = P M (|v⟩ ⊗ 1)`. -/
theorem mul_insL_mul_proj (hPr : Mf * ((1 : Matrix H H ℂ) ⊗ₖ Pm) = Pm * Mf) (v : H → ℂ) :
    Mf * insL (V := H) v * Pm = Pm * (Mf * insL (V := H) v) := by
  have e : insL (V := H) v * Pm = ((1 : Matrix H H ℂ) ⊗ₖ Pm) * insL (V := H) v := by
    rw [kron_mul_insL, Matrix.one_mulVec]
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, hPr, Matrix.mul_assoc]

/-- `M (1 ⊗ |v⟩) P = P M (1 ⊗ |v⟩)`. -/
theorem mul_insR_mul_proj (hPl : Mf * (Pm ⊗ₖ (1 : Matrix H H ℂ)) = Pm * Mf) (v : H → ℂ) :
    Mf * insR (V := H) v * Pm = Pm * (Mf * insR (V := H) v) := by
  have e : insR (V := H) v * Pm = (Pm ⊗ₖ (1 : Matrix H H ℂ)) * insR (V := H) v := by
    rw [kron_mul_insR, Matrix.one_mulVec]
  rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, hPl, Matrix.mul_assoc]

/-- **The restriction is multiplicative**: `m (ρ ⊗ ρ) = ρ μ_𝒩`, `μ_𝒩 = ι^* (P M) (ι ⊗ ι)`. -/
theorem restrictNum_mul (hι : ιᴴ * ι = 1) (hr : ι * ιᴴ = Pm) (hΦ : Φ * Φᴴ = 1)
    (hPl : Mf * (Pm ⊗ₖ (1 : Matrix H H ℂ)) = Pm * Mf) :
    wholeMul Mf Φ * (restrictNum ι Φ ⊗ₖ restrictNum ι Φ) = restrictNum ι Φ * (ιᴴ * (Pm * Mf) * (ι ⊗ₖ ι)) := by
  have e1 : (Φ ⊗ₖ Φ) * (restrictNum ι Φ ⊗ₖ restrictNum ι Φ) = ι ⊗ₖ ι := by
    rw [← Matrix.mul_kronecker_mul, restrictNum, ← Matrix.mul_assoc, hΦ, Matrix.one_mul]
  have e2 : Mf * (ι ⊗ₖ ι) = Pm * Mf * (ι ⊗ₖ ι) := by
    have k : ι ⊗ₖ ι = (Pm ⊗ₖ (1 : Matrix H H ℂ)) * (ι ⊗ₖ ι) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, proj_mul_iota hι hr]
    conv_lhs => rw [k]
    rw [← Matrix.mul_assoc, hPl]
  have e3 : ι * (ιᴴ * (Pm * Mf) * (ι ⊗ₖ ι)) = Pm * Mf * (ι ⊗ₖ ι) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hr, ← Matrix.mul_assoc Pm Pm, restrictProj_idem_of_iota hι hr]
  rw [wholeMul, Matrix.mul_assoc (Φᴴ * Mf), e1, restrictNum, Matrix.mul_assoc Φᴴ ι, e3, Matrix.mul_assoc Φᴴ Mf, e2]

/-- **The restriction carries the unit of `𝒩` to the numbering projection of the unit**:
`ρ (ι^* P η) = (Φ^* P Φ)(Φ^* η)`. -/
theorem restrictNum_unit (hι : ιᴴ * ι = 1) (hr : ι * ιᴴ = Pm) (hΦ : Φ * Φᴴ = 1) (η : Matrix H Unit ℂ) :
    restrictNum ι Φ * (ιᴴ * (Pm * η)) = restrictProj Pm Φ * (Φᴴ * η) := by
  have a : restrictNum ι Φ * (ιᴴ * (Pm * η)) = Φᴴ * (Pm * η) := by
    rw [restrictNum, Matrix.mul_assoc, ← Matrix.mul_assoc ι, hr, ← Matrix.mul_assoc Pm, restrictProj_idem_of_iota hι hr]
  have b : restrictProj Pm Φ * (Φᴴ * η) = Φᴴ * (Pm * η) := by
    rw [restrictProj, Matrix.mul_assoc, ← Matrix.mul_assoc Φ, hΦ, Matrix.one_mul, Matrix.mul_assoc]
  rw [a, b]

/-- **The restriction is an isometry**: `ρ^* ρ = 1`. -/
theorem restrictNum_isometry (hι : ιᴴ * ι = 1) (hΦ : Φ * Φᴴ = 1) : (restrictNum ι Φ)ᴴ * restrictNum ι Φ = 1 := by
  rw [restrictNum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Φ, hΦ, Matrix.one_mul, hι]

/-- **The range of the restriction is the numberings**: `ρ ρ^* = Φ^* P Φ`. -/
theorem restrictNum_range (hr : ι * ιᴴ = Pm) : restrictNum ι Φ * (restrictNum ι Φ)ᴴ = restrictProj Pm Φ := by
  rw [restrictNum, restrictProj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc ι, hr, Matrix.mul_assoc]

theorem wholeMul_insL (u : L → ℂ) :
    wholeMul Mf Φ * insL (V := L) u = Φᴴ * (Mf * insL (V := H) (Φ *ᵥ u)) * Φ := by
  rw [wholeMul, Matrix.mul_assoc, kron_mul_insL]
  simp only [Matrix.mul_assoc]

theorem wholeMul_insR (u : L → ℂ) :
    wholeMul Mf Φ * insR (V := L) u = Φᴴ * (Mf * insR (V := H) (Φ *ᵥ u)) * Φ := by
  rw [wholeMul, Matrix.mul_assoc, kron_mul_insR]
  simp only [Matrix.mul_assoc]

/-- **The two actions of the numbering projection agree**: under the unit laws `M (η ⊗ 1) = 1 = M (1 ⊗ η)`,
`L_{Pe} = Φ^* P Φ = R_{Pe}` for `e = Φ^* η`. -/
theorem restrictProj_actions (hΦ : Φ * Φᴴ = 1) (hPl : Mf * (Pm ⊗ₖ (1 : Matrix H H ℂ)) = Pm * Mf)
    (hPr : Mf * ((1 : Matrix H H ℂ) ⊗ₖ Pm) = Pm * Mf) (η : H → ℂ)
    (hul : Mf * insL (V := H) η = 1) (hur : Mf * insR (V := H) η = 1) :
    wholeMul Mf Φ * insL (V := L) (restrictProj Pm Φ *ᵥ (Φᴴ *ᵥ η)) = restrictProj Pm Φ ∧
      wholeMul Mf Φ * insR (V := L) (restrictProj Pm Φ *ᵥ (Φᴴ *ᵥ η)) = restrictProj Pm Φ := by
  have hm : Φ * (Φᴴ * Pm * Φ) * Φᴴ = Pm := by
    simp only [← Matrix.mul_assoc, hΦ, Matrix.one_mul]
    rw [Matrix.mul_assoc, hΦ, Matrix.mul_one]
  have hv : Φ *ᵥ (restrictProj Pm Φ *ᵥ (Φᴴ *ᵥ η)) = Pm *ᵥ η := by
    rw [restrictProj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hm]
  refine ⟨?_, ?_⟩
  · rw [wholeMul_insL, hv, mul_insL_projVec hPl, hul, Matrix.mul_one, restrictProj]
  · rw [wholeMul_insR, hv, mul_insR_projVec hPr, hur, Matrix.mul_one, restrictProj]

/-- At a vector of the range of `ι`, the left multiplication of the lists is that of `𝒩` carried by `ι`. -/
theorem mul_insL_proj (hι : ιᴴ * ι = 1) (hr : ι * ιᴴ = Pm) (hPl : Mf * (Pm ⊗ₖ (1 : Matrix H H ℂ)) = Pm * Mf)
    (hPr : Mf * ((1 : Matrix H H ℂ) ⊗ₖ Pm) = Pm * Mf) (z : Fin k → ℂ) :
    Mf * insL (V := H) (ι *ᵥ z) = ι * ((ιᴴ * (Pm * Mf) * (ι ⊗ₖ ι)) * insL (V := Fin k) z) * ιᴴ := by
  have hP : Pm *ᵥ (ι *ᵥ z) = ι *ᵥ z := by rw [Matrix.mulVec_mulVec, proj_mul_iota hι hr]
  have a1 : Mf * insL (V := H) (ι *ᵥ z) = Pm * (Mf * insL (V := H) (ι *ᵥ z)) := by
    rw [← mul_insL_projVec hPl, hP]
  have a2 : Mf * insL (V := H) (ι *ᵥ z) * Pm = Mf * insL (V := H) (ι *ᵥ z) := by
    rw [mul_insL_mul_proj hPr, ← a1]
  have a3 : (ι ⊗ₖ ι) * insL (V := Fin k) z = insL (V := H) (ι *ᵥ z) * ι := kron_mul_insL ι ι z
  have hC : (ιᴴ * (Pm * Mf) * (ι ⊗ₖ ι)) * insL (V := Fin k) z = ιᴴ * (Mf * insL (V := H) (ι *ᵥ z)) * ι := by
    rw [Matrix.mul_assoc _ (ι ⊗ₖ ι), a3, ← Matrix.mul_assoc ιᴴ Pm Mf, iota_adj_mul_proj hι hr]
    simp only [Matrix.mul_assoc]
  rw [hC]
  calc Mf * insL (V := H) (ι *ᵥ z) = Pm * (Mf * insL (V := H) (ι *ᵥ z)) * Pm := by rw [← a1, a2]
    _ = _ := by rw [← hr]; simp only [Matrix.mul_assoc]

/-- At a vector of the range of `ι`, the right multiplication of the lists is that of `𝒩` carried by `ι`. -/
theorem mul_insR_proj (hι : ιᴴ * ι = 1) (hr : ι * ιᴴ = Pm) (hPl : Mf * (Pm ⊗ₖ (1 : Matrix H H ℂ)) = Pm * Mf)
    (hPr : Mf * ((1 : Matrix H H ℂ) ⊗ₖ Pm) = Pm * Mf) (z : Fin k → ℂ) :
    Mf * insR (V := H) (ι *ᵥ z) = ι * ((ιᴴ * (Pm * Mf) * (ι ⊗ₖ ι)) * insR (V := Fin k) z) * ιᴴ := by
  have hP : Pm *ᵥ (ι *ᵥ z) = ι *ᵥ z := by rw [Matrix.mulVec_mulVec, proj_mul_iota hι hr]
  have a1 : Mf * insR (V := H) (ι *ᵥ z) = Pm * (Mf * insR (V := H) (ι *ᵥ z)) := by
    rw [← mul_insR_projVec hPr, hP]
  have a2 : Mf * insR (V := H) (ι *ᵥ z) * Pm = Mf * insR (V := H) (ι *ᵥ z) := by
    rw [mul_insR_mul_proj hPl, ← a1]
  have a3 : (ι ⊗ₖ ι) * insR (V := Fin k) z = insR (V := H) (ι *ᵥ z) * ι := kron_mul_insR ι ι z
  have hC : (ιᴴ * (Pm * Mf) * (ι ⊗ₖ ι)) * insR (V := Fin k) z = ιᴴ * (Mf * insR (V := H) (ι *ᵥ z)) * ι := by
    rw [Matrix.mul_assoc _ (ι ⊗ₖ ι), a3, ← Matrix.mul_assoc ιᴴ Pm Mf, iota_adj_mul_proj hι hr]
    simp only [Matrix.mul_assoc]
  rw [hC]
  calc Mf * insR (V := H) (ι *ᵥ z) = Pm * (Mf * insR (V := H) (ι *ᵥ z)) * Pm := by rw [← a1, a2]
    _ = _ := by rw [← hr]; simp only [Matrix.mul_assoc]

/-- **The restriction carries the centre of `𝒩` into the centre**: if the two multiplications by `z` agree in `𝒩`,
those by `ρ z` agree on the realised wire, `L_{ρ z} = R_{ρ z}`. -/
theorem restrictNum_central (hι : ιᴴ * ι = 1) (hr : ι * ιᴴ = Pm) (hΦ : Φ * Φᴴ = 1)
    (hPl : Mf * (Pm ⊗ₖ (1 : Matrix H H ℂ)) = Pm * Mf) (hPr : Mf * ((1 : Matrix H H ℂ) ⊗ₖ Pm) = Pm * Mf)
    (z : Fin k → ℂ)
    (hz : (ιᴴ * (Pm * Mf) * (ι ⊗ₖ ι)) * insL (V := Fin k) z = (ιᴴ * (Pm * Mf) * (ι ⊗ₖ ι)) * insR (V := Fin k) z) :
    wholeMul Mf Φ * insL (V := L) (restrictNum ι Φ *ᵥ z) = wholeMul Mf Φ * insR (V := L) (restrictNum ι Φ *ᵥ z) := by
  have hv : Φ *ᵥ (restrictNum ι Φ *ᵥ z) = ι *ᵥ z := by
    rw [restrictNum, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hΦ, Matrix.one_mul]
  rw [wholeMul_insL, wholeMul_insR, hv, mul_insL_proj hι hr hPl hPr, mul_insR_proj hι hr hPl hPr, hz]

end Restriction

end SymPlGH.Paper.Section15Steps
