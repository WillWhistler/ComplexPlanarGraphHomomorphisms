module

public import SymPlGH.Paper.Section15StepsStringPassages

/-!
# Section 15.11, Lemma 15.38 (7g): carrying a passage across a coisometry

The step of the induction of Lemma 15.38: a map `Θ : 𝒳 → 𝒴` with `Θ Θ^* = κ Q` and `Θ^* Θ = κ E` for two
orthogonal projections `Q`, `E` and a real `κ ≠ 0` (the identities (15.theta), `κ = 1/n_R²`) carries a
passage `c` of a label wire `D` through the range of a projection `P ≥ E` that commutes with `E` to the
passage `c' = κ⁻¹ (Θ ⊗ 1) c (1 ⊗ Θ^*)` through the range of `Q` (15.thetapass).

* `passageBlock_sandwich`: the entries of `(A ⊗ 1) c (1 ⊗ B)` are `A B(a, b) B`.
* `thetaPass`: the carried passage; `ThetaData.onRange`: it is a passage on the range of `Q`;
  `ThetaData.commutes`: `c' (1 ⊗ Θ) = (Θ ⊗ 1) c`; `ThetaData.actions`: it commutes with every map that
  `Θ` intertwines with a map commuting with `c`; `ThetaData.transparent`: `Θ v` is transparent for `c'`
  when `v = E v` is transparent for `c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Sandwich

variable {D X Y X' Y' : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y]
  [DecidableEq Y] [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']

/-- **The entries of `(A ⊗ 1) c (1 ⊗ B)`** are `A B(a, b) B`. -/
theorem passageBlock_sandwich (A : Matrix Y X ℂ) (c : Matrix (X × D) (D × X') ℂ) (B : Matrix X' Y ℂ)
    (a b : D) :
    passageBlock ((A ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ B)) a b =
      A * Matrix.of (fun x x' => c (x, a) (b, x')) * B := by
  ext y y'
  simp only [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Matrix.of_apply]

theorem passageBlock_smul (κ : ℂ) (c : Matrix (X × D) (D × X) ℂ) (a b : D) :
    passageBlock (κ • c) a b = κ • passageBlock c a b := by
  ext x x'
  rfl

theorem kronOne_mul_kronOne (A : Matrix Y X ℂ) (B : Matrix X X' ℂ) :
    (A ⊗ₖ (1 : Matrix D D ℂ)) * (B ⊗ₖ (1 : Matrix D D ℂ)) = (A * B) ⊗ₖ (1 : Matrix D D ℂ) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem oneKron_mul_oneKron (A : Matrix Y X ℂ) (B : Matrix X X' ℂ) :
    ((1 : Matrix D D ℂ) ⊗ₖ A) * ((1 : Matrix D D ℂ) ⊗ₖ B) = (1 : Matrix D D ℂ) ⊗ₖ (A * B) := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

end Sandwich

section Step

variable {D X Y : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The passage carried across `Θ`**: `c' = κ⁻¹ (Θ ⊗ 1) c (1 ⊗ Θ^*)` (15.thetapass). -/
def thetaPass (κ : ℂ) (Θ : Matrix Y X ℂ) (c : Matrix (X × D) (D × X) ℂ) : Matrix (Y × D) (D × Y) ℂ :=
  κ⁻¹ • ((Θ ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ Θᴴ))

/-- The entries of the carried passage: `κ⁻¹ Θ B(a, b) Θ^*`. -/
theorem passageBlock_thetaPass (κ : ℂ) (Θ : Matrix Y X ℂ) (c : Matrix (X × D) (D × X) ℂ) (a b : D) :
    passageBlock (thetaPass κ Θ c) a b = κ⁻¹ • (Θ * passageBlock c a b * Θᴴ) := by
  rw [thetaPass, passageBlock_smul, passageBlock_sandwich]
  rfl

/-- The data of the step: `Θ Θ^* = κ Q`, `Θ^* Θ = κ E`, `Q`, `E`, `P` orthogonal projections, `κ` real and
not zero, and `E ≤ P`. -/
structure ThetaData (κ : ℂ) (Θ : Matrix Y X ℂ) (Q : Matrix Y Y ℂ) (E P : Matrix X X ℂ) : Prop where
  ne : κ ≠ 0
  real : star κ = κ
  coiso : Θ * Θᴴ = κ • Q
  iso : Θᴴ * Θ = κ • E
  Q_herm : Qᴴ = Q
  Q_idem : Q * Q = Q
  E_herm : Eᴴ = E
  E_idem : E * E = E
  P_herm : Pᴴ = P
  EP : E * P = E

namespace ThetaData

variable {κ : ℂ} {Θ : Matrix Y X ℂ} {Q : Matrix Y Y ℂ} {E P : Matrix X X ℂ} (h : ThetaData κ Θ Q E P)
include h

theorem PE : P * E = E := by
  have e := congrArg conjTranspose h.EP
  rwa [conjTranspose_mul, h.E_herm, h.P_herm] at e

theorem mul_E : Θ * E = Θ := by
  have hW : (Θ * (1 - E))ᴴ * (Θ * (1 - E)) = 0 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Θᴴ, h.iso, conjTranspose_sub,
      conjTranspose_one, h.E_herm, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
      h.E_idem, sub_self, Matrix.mul_zero, smul_zero]
  have hz := Matrix.conjTranspose_mul_self_eq_zero.mp hW
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hz
  exact hz.symm

theorem E_mul_adj : E * Θᴴ = Θᴴ := by
  have e := congrArg conjTranspose h.mul_E
  rwa [conjTranspose_mul, h.E_herm] at e

theorem Q_mul : Q * Θ = Θ := by
  have e : (κ • Q) * Θ = κ • Θ := by
    rw [← h.coiso, Matrix.mul_assoc, h.iso, Matrix.mul_smul, h.mul_E]
  rw [Matrix.smul_mul] at e
  exact smul_right_injective _ h.ne e

theorem adj_mul_Q : Θᴴ * Q = Θᴴ := by
  have e := congrArg conjTranspose h.Q_mul
  rwa [conjTranspose_mul, h.Q_herm] at e

theorem mul_P : Θ * P = Θ := by
  rw [← h.mul_E, Matrix.mul_assoc, h.EP]

theorem P_mul_adj : P * Θᴴ = Θᴴ := by
  have e := congrArg conjTranspose h.mul_P
  rwa [conjTranspose_mul, h.P_herm] at e

theorem sandwich_E : Θ * E * Θᴴ = κ • Q := by
  rw [h.mul_E, h.coiso]

theorem kappa_inv_real : star κ⁻¹ = κ⁻¹ := by
  rw [star_inv₀, h.real]

/-- The adjoint of the carried passage. -/
theorem thetaPass_adj (c : Matrix (X × D) (D × X) ℂ) :
    (thetaPass κ Θ c)ᴴ = κ⁻¹ • (((1 : Matrix D D ℂ) ⊗ₖ Θ) * cᴴ * (Θᴴ ⊗ₖ (1 : Matrix D D ℂ))) := by
  rw [thetaPass, conjTranspose_smul, h.kappa_inv_real, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

variable {c : Matrix (X × D) (D × X) ℂ} (hc : PassageOnRange P c) (hE : CommutesPass c c E)
include hc hE

/-- **The carried passage is a passage on the range of `Q`.** -/
theorem onRange : PassageOnRange Q (thetaPass κ Θ c) := by
  have hb : ∀ a b, passageBlock c a b * E = E * passageBlock c a b :=
    (commutesPass_iff_block c c E).mp hE
  have hk : κ⁻¹ * κ⁻¹ * κ * κ = 1 := by field_simp [h.ne]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  unfold CommutesPass at hE
  refine ⟨?_, ?_, fun a b => ?_, fun x a b => ?_, fun a => ?_, fun x => ?_⟩
  · rw [h.thetaPass_adj, thetaPass, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have e : ((1 : Matrix D D ℂ) ⊗ₖ Θ) * cᴴ * (Θᴴ ⊗ₖ (1 : Matrix D D ℂ)) *
        ((Θ ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ Θᴴ)) =
        κ • ((1 : Matrix D D ℂ) ⊗ₖ (Θ * E * Θᴴ)) := by
      calc _ = ((1 : Matrix D D ℂ) ⊗ₖ Θ) * cᴴ * ((Θᴴ * Θ) ⊗ₖ (1 : Matrix D D ℂ)) * c *
            ((1 : Matrix D D ℂ) ⊗ₖ Θᴴ) := by
            rw [← kronOne_mul_kronOne]; simp only [Matrix.mul_assoc]
        _ = κ • (((1 : Matrix D D ℂ) ⊗ₖ Θ) * (cᴴ * c) * ((1 : Matrix D D ℂ) ⊗ₖ E) *
            ((1 : Matrix D D ℂ) ⊗ₖ Θᴴ)) := by
            rw [h.iso, smul_kronecker]
            simp only [Matrix.mul_smul, Matrix.smul_mul]
            rw [Matrix.mul_assoc _ (E ⊗ₖ _) c, ← hE]
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [h1, oneKron_mul_oneKron, oneKron_mul_oneKron, oneKron_mul_oneKron, Matrix.mul_assoc Θ P E, h.PE]
    rw [e, h.sandwich_E, kronecker_smul, smul_smul, smul_smul, hk, one_smul]
  · rw [h.thetaPass_adj, thetaPass, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have e : (Θ ⊗ₖ (1 : Matrix D D ℂ)) * c * ((1 : Matrix D D ℂ) ⊗ₖ Θᴴ) *
        (((1 : Matrix D D ℂ) ⊗ₖ Θ) * cᴴ * (Θᴴ ⊗ₖ (1 : Matrix D D ℂ))) =
        κ • ((Θ * E * Θᴴ) ⊗ₖ (1 : Matrix D D ℂ)) := by
      calc _ = (Θ ⊗ₖ (1 : Matrix D D ℂ)) * (c * ((1 : Matrix D D ℂ) ⊗ₖ (Θᴴ * Θ))) * cᴴ *
            (Θᴴ ⊗ₖ (1 : Matrix D D ℂ)) := by
            rw [← oneKron_mul_oneKron]; simp only [Matrix.mul_assoc]
        _ = κ • ((Θ ⊗ₖ (1 : Matrix D D ℂ)) * (E ⊗ₖ (1 : Matrix D D ℂ)) * (c * cᴴ) *
            (Θᴴ ⊗ₖ (1 : Matrix D D ℂ))) := by
            rw [h.iso, kronecker_smul, Matrix.mul_smul, hE]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = _ := by
            rw [h2, kronOne_mul_kronOne, kronOne_mul_kronOne, kronOne_mul_kronOne, Matrix.mul_assoc Θ E P, h.EP]
    rw [e, h.sandwich_E, smul_kronecker, smul_smul, smul_smul, hk, one_smul]
  · rw [passageBlock_thetaPass, Matrix.smul_mul, Matrix.mul_smul]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_assoc, h.adj_mul_Q]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.Q_mul, Matrix.mul_assoc]
  · rw [passageBlock_thetaPass, passageBlock_thetaPass, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have e : Θ * passageBlock c a x * Θᴴ * (Θ * passageBlock c b x * Θᴴ) =
        κ • (Θ * (passageBlock c a x * passageBlock c b x) * Θᴴ) := by
      calc _ = Θ * passageBlock c a x * (Θᴴ * Θ) * passageBlock c b x * Θᴴ := by
            simp only [Matrix.mul_assoc]
        _ = κ • (Θ * (passageBlock c a x * E) * passageBlock c b x * Θᴴ) := by
            rw [h.iso]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = κ • (Θ * E * (passageBlock c a x * passageBlock c b x) * Θᴴ) := by
            rw [hb]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [h.mul_E]
    rw [e, h4, smul_smul]
    split_ifs
    · rw [show κ⁻¹ * κ⁻¹ * κ = κ⁻¹ by field_simp [h.ne]]
    · simp
  · rw [show (∑ x, passageBlock (thetaPass κ Θ c) a x) = κ⁻¹ • (Θ * (∑ x, passageBlock c a x) * Θᴴ) by
      simp only [passageBlock_thetaPass, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]]
    rw [h5, h.mul_P, h.coiso, smul_smul, inv_mul_cancel₀ h.ne, one_smul]
  · rw [show (∑ a, passageBlock (thetaPass κ Θ c) a x) = κ⁻¹ • (Θ * (∑ a, passageBlock c a x) * Θᴴ) by
      simp only [passageBlock_thetaPass, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]]
    rw [h6, h.mul_P, h.coiso, smul_smul, inv_mul_cancel₀ h.ne, one_smul]

omit hc in
/-- **`Θ` commutes with the passages**: `c' (1 ⊗ Θ) = (Θ ⊗ 1) c` (15.thetapass). -/
theorem commutes : CommutesPass c (thetaPass κ Θ c) Θ := by
  unfold CommutesPass at hE ⊢
  rw [thetaPass, Matrix.smul_mul, Matrix.mul_assoc, oneKron_mul_oneKron, h.iso, kronecker_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [inv_mul_cancel₀ h.ne, one_smul, Matrix.mul_assoc, hE, ← Matrix.mul_assoc, kronOne_mul_kronOne, h.mul_E]

omit hc in
/-- **The adjoint of `Θ` commutes with the passages**: `c (1 ⊗ Θ^*) = (Θ^* ⊗ 1) c'`. -/
theorem commutes_adj : CommutesPass (thetaPass κ Θ c) c Θᴴ := by
  unfold CommutesPass at hE ⊢
  rw [thetaPass, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, kronOne_mul_kronOne, h.iso,
    smul_kronecker]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [inv_mul_cancel₀ h.ne, one_smul, ← hE, Matrix.mul_assoc, oneKron_mul_oneKron, h.E_mul_adj]

omit hc hE in
/-- **The carried passage commutes with the maps that `Θ` intertwines**: if `Θ g = f Θ` and `Θ^* f = g Θ^*`
and the entries of `c` commute with `g`, the entries of `c'` commute with `f`. -/
theorem actions {f : Matrix Y Y ℂ} {g : Matrix X X ℂ} (hf : Θ * g = f * Θ) (hf' : Θᴴ * f = g * Θᴴ)
    (hg : ∀ a b, passageBlock c a b * g = g * passageBlock c a b) (a b : D) :
    passageBlock (thetaPass κ Θ c) a b * f = f * passageBlock (thetaPass κ Θ c) a b := by
  rw [passageBlock_thetaPass, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [Matrix.mul_assoc, hf', ← Matrix.mul_assoc, Matrix.mul_assoc Θ, hg, ← Matrix.mul_assoc, hf]
  simp only [Matrix.mul_assoc]

omit hc hE in
/-- **The carried passage commutes with the maps that commute with `Q`** and that `Θ` intertwines with a
map commuting with `E` and with the entries of `c`. -/
theorem actions_of_comm {f : Matrix Y Y ℂ} {g : Matrix X X ℂ} (hf : Θ * g = f * Θ) (hfQ : f * Q = Q * f)
    (hgE : g * E = E * g) (hg : ∀ a b, passageBlock c a b * g = g * passageBlock c a b) (a b : D) :
    passageBlock (thetaPass κ Θ c) a b * f = f * passageBlock (thetaPass κ Θ c) a b := by
  have hQ : Q = κ⁻¹ • (Θ * Θᴴ) := by rw [h.coiso, smul_smul, inv_mul_cancel₀ h.ne, one_smul]
  have hf' : Θᴴ * f = g * Θᴴ := by
    calc Θᴴ * f = Θᴴ * Q * f := by rw [h.adj_mul_Q]
      _ = Θᴴ * (f * Q) := by rw [Matrix.mul_assoc, hfQ]
      _ = κ⁻¹ • (Θᴴ * (f * Θ) * Θᴴ) := by
          rw [hQ]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = κ⁻¹ • ((Θᴴ * Θ) * g * Θᴴ) := by rw [← hf]; simp only [Matrix.mul_assoc]
      _ = g * Θᴴ := by
          rw [h.iso, Matrix.smul_mul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ h.ne, one_smul, ← hgE,
            Matrix.mul_assoc, h.E_mul_adj]
  exact h.actions hf hf' hg a b

omit hc hE in
/-- **Transparency is carried**: a vector `v = E v` transparent for `c` has its image `Θ v` transparent for
`c'`. -/
theorem transparent {v : X → ℂ} (hv : E *ᵥ v = v) (ht : Transparent c v) :
    Transparent (thetaPass κ Θ c) (Θ *ᵥ v) := by
  intro a b
  rw [passageBlock_thetaPass, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h.iso, Matrix.smul_mulVec, hv, Matrix.mulVec_smul,
    ht a b, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ h.ne, one_smul]
  split_ifs <;> simp

end ThetaData

end Step

end SymPlGH.Paper.Section15Steps
