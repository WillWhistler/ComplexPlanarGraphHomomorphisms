module

public import SymPlGH.Paper.Section14StepsDisplacementRuns
public import SymPlGH.Paper.Section14StepsClassChannel

/-!
# A displacement wire runs with an array of projections (Lemma 14.24, Step E; Lemma 14.42)

Let `𝕄 = W 𝒜` be a displacement wire with the passage `P_{zx}[𝕄]` of its own colour (14.chart), and let
`c = (c_{J'J})` be an array of operators on the colours indexed by the labels of a wire `𝔻`, with
`∑_J c_{J₁J} c_{J₂J} = [J₁ = J₂]` and the induced array `ĉ_{J'J}(Y) = ∑_{J''} c_{J''J} Y c_{J''J'}` (`chat`).
Then:

* (14.hatprod) `ĉ_{J'J}(Y₁Y₂) = ∑_{J''} ĉ_{J''J}(Y₁) ĉ_{J'J''}(Y₂)` (`chat_mul`);
* `chat_dlt`: when the entries `(c_{J''J}(z, x))_{J'', J}`, for fixed `x`, are pairwise orthogonal projections in
  `z`, `ĉ_{J'J}(δ_x) = ∑_z c_{J'J}(z, x) δ_z`;
* `array_runsFrom` (**the computation `the wire runs from u to u'` with `ĉ` in place of `κ`**): if `ĉ` carries
  `𝕄` into itself with the compressions `R_{J'J}`, then
  `∑_{x', J''} c_{J''J}(x', x) P_{zx'} R_{J'J''} = ∑_{z', J''} c_{J'J''}(z, z') R_{J''J} P_{z'x}`, relation (14.yb) with
  the coefficients of `c` in place of those of the passage of `C`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCrossingArray

open Matrix SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementRuns SymPlGH.Paper.StepsClassChannel
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
variable {L : Λ → Λ → Matrix ι ι ℂ}

theorem chat_finsum {κ : Type} (s : Finset κ) (J' J : Λ) (Y : κ → Matrix ι ι ℂ) :
    chat L J' J (∑ i ∈ s, Y i) = ∑ i ∈ s, chat L J' J (Y i) := by
  simp only [chat, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

/-- **(14.hatprod)**: `ĉ_{J'J}(Y₁Y₂) = ∑_{J''} ĉ_{J''J}(Y₁) ĉ_{J'J''}(Y₂)`. -/
theorem chat_mul (hsum : ∀ J₁ J₂, ∑ J, L J₁ J * L J₂ J = if J₁ = J₂ then 1 else 0) (J' J : Λ)
    (Y₁ Y₂ : Matrix ι ι ℂ) :
    chat L J' J (Y₁ * Y₂) = ∑ J'', chat L J'' J Y₁ * chat L J' J'' Y₂ := by
  have e : ∀ J'', chat L J'' J Y₁ * chat L J' J'' Y₂ =
      ∑ a, ∑ b, L a J * Y₁ * (L a J'' * L b J'') * Y₂ * L b J' := fun J'' => by
    simp only [chat, Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]
    exact Finset.sum_comm
  simp only [e]
  rw [Finset.sum_comm]
  simp only [chat]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hsum]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [Matrix.mul_assoc]

variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d} (M : DisplacementWire A)

/-- **The wire runs with the array `ĉ`** (Step E, `the wire runs from u to u'` with `ĉ` in place of `κ`). -/
theorem array_runsFrom (hsum : ∀ J₁ J₂, ∑ J, L J₁ J * L J₂ J = if J₁ = J₂ then 1 else 0)
    (hd : ∀ J' J x, chat L J' J (dlt x) = ∑ z, L J' J z x • dlt z)
    (R : Λ → Λ → Matrix (Fin r) (Fin r) ℂ) (hR : ∀ J' J c, chat L J' J (elt M c) = elt M (R J' J *ᵥ c))
    (z : ι) (J' J : Λ) (x : ι) :
    ∑ x', ∑ J'', L J'' J x' x • (pass M z x' * R J' J'') = ∑ z', ∑ J'', L J' J'' z z' • (R J'' J * pass M z' x) := by
  let V₁ : (Fin r → ℂ) → ι → Fin r → ℂ := fun c z₀ =>
    ∑ x', ∑ J'', L J'' J x' x • (pass M z₀ x' *ᵥ (R J' J'' *ᵥ c))
  let V₂ : (Fin r → ℂ) → ι → Fin r → ℂ := fun c z₀ =>
    ∑ z', ∑ J'', L J' J'' z₀ z' • (R J'' J *ᵥ (pass M z' x *ᵥ c))
  have key : ∀ c, V₁ c = V₂ c := by
    intro c
    apply col_injective M
    have one : chat L J' J (dlt x * elt M c) = ∑ z₀, elt M (V₁ c z₀) * dlt z₀ := by
      rw [chat_mul hsum]
      simp only [hd, hR, Finset.sum_mul, Matrix.smul_mul, chart, Finset.smul_sum]
      simp only [V₁, elt_sum, elt_smul, Finset.sum_mul, Matrix.smul_mul]
      rw [sum3_last]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have two : chat L J' J (dlt x * elt M c) = ∑ z₀, elt M (V₂ c z₀) * dlt z₀ := by
      rw [chart, chat_finsum]
      simp only [chat_mul hsum, hR, hd, Finset.mul_sum, Matrix.mul_smul]
      simp only [V₂, elt_sum, elt_smul, Finset.sum_mul, Matrix.smul_mul]
      rw [sum3_last]
    rw [← one, ← two]
  ext g g'
  have h := congrFun (congrFun (key (Pi.single g' 1)) z) g
  simp only [V₁, V₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec_mulVec, mulVec_single_one] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simpa only [Matrix.col_apply] using h

end SymPlGH.Paper.StepsCrossingArray
