module

public import SymPlGH.Evaluation.Odd.Record.ReaderCutCounts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The multiplicities of a relative tensor product over a coefficient algebra (Lemma 15.17)

Lemma 15.17 (the reader of the point at `(i, j)`: the projection of `Y_ij` onto
`S_i^v ⊗_(L_i) φ S_j`), Lemma 15.17 (the multiplicities of the selected pieces), notes: `N_Y = M_iᵗ U_φ M_j`.

The reader onto `X ⊗_L Y` is the balancing projection `Θ = ∑_k r_X(x_k) ⊗ l_Y(y_k)` of a separability element
`∑_k x_k ⊗ y_k` of the coefficient algebra `L`, whose block traces satisfy `∑_k τ_β(x_k) τ_β'(y_k) = [β = β']`.
Suppose the right action of `L` on `X` has the multiplicity matrix `M_X` against the left blocks `e_α`, that is
`tr (e_α r(x)) = d_α ∑_β M_X[β, α] τ_β(x)`, and the left action on `Y` has total multiplicities `M_Y d`, that is
`tr l(y) = ∑_β (M_Y d)_β τ_β(y)`. Then `tr ((e_α ⊗ 1) Θ) = d_α ((M_Xᵗ M_Y) d)_α` (`trace_balanced_left`), and
symmetrically on the right (`trace_balanced_right`). With `M_Y = U M_j` for the matching `φ` of the coefficient
blocks this is the premise `hΘ` of `trace_leftCut_eq` with `N = M_iᵗ U M_j` (`trace_reader_left`,
`trace_reader_right`). The multiplicity premises are read off block traces (`mulVec_eq_of_traces`,
`transpose_mulVec_eq_of_traces`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section Balanced

variable {𝕜 : Type} [Field 𝕜] {α ℓ κ X Y : Type} [Fintype α] [Fintype ℓ] [DecidableEq ℓ] [Fintype κ]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
/-- The trace of a cut on the second leg of a sum of Kronecker products. -/
theorem trace_sum_mul_one_kron (B : κ → Matrix X X 𝕜) (ρ : κ → Matrix Y Y 𝕜) (A : Matrix Y Y 𝕜) :
    ((∑ k, B k ⊗ₖ ρ k) * ((1 : Matrix X X 𝕜) ⊗ₖ A)).trace = ∑ k, (B k).trace * (ρ k * A).trace := by
  rw [Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker]

/-- A sum of products of pairings separated by `t, t'` is the pairing of `f` and `g`. -/
theorem sum_sep (t t' : κ → ℓ → 𝕜) (hsep : ∀ β β', ∑ k, t k β * t' k β' = if β = β' then 1 else 0)
    (f g : ℓ → 𝕜) : ∑ k, (∑ β, f β * t k β) * (∑ β', g β' * t' k β') = ∑ β, f β * g β := by
  have h : ∑ k, (∑ β, f β * t k β) * (∑ β', g β' * t' k β') =
      ∑ β', ∑ β, f β * g β' * ∑ k, t k β * t' k β' := by
    conv_rhs => simp only [Finset.mul_sum]
    conv_lhs => simp only [Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun β' _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  simp only [hsep, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The left counts of a balanced product** (Lemma 15.17): `tr ((e_α ⊗ 1) Θ) = d_α ((M_Xᵗ M_Y) d)_α`. -/
theorem trace_balanced_left (RX : κ → Matrix X X 𝕜) (LY : κ → Matrix Y Y 𝕜) (e : α → Matrix X X 𝕜)
    (t t' : κ → ℓ → 𝕜) (hsep : ∀ β β', ∑ k, t k β * t' k β' = if β = β' then 1 else 0)
    (MX MY : Matrix ℓ α 𝕜) (d : α → 𝕜)
    (hX : ∀ a k, (e a * RX k).trace = d a * ∑ β, MX β a * t k β)
    (hY : ∀ k, (LY k).trace = ∑ β, (MY *ᵥ d) β * t' k β) (a : α) :
    ((e a ⊗ₖ (1 : Matrix Y Y 𝕜)) * ∑ k, RX k ⊗ₖ LY k).trace = d a * ((MXᵀ * MY) *ᵥ d) a := by
  rw [trace_kron_one_mul_sum]
  simp only [hX, hY]
  have e1 : ∀ k, d a * (∑ β, MX β a * t k β) * ∑ β, (MY *ᵥ d) β * t' k β =
      d a * ((∑ β, MX β a * t k β) * ∑ β, (MY *ᵥ d) β * t' k β) := fun k => by ring
  simp only [e1, ← Finset.mul_sum, sum_sep t t' hsep]
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

omit [DecidableEq Y] in
/-- **The right counts of a balanced product**: `tr (Θ (1 ⊗ ê_γ)) = d_γ ((M_Xᵗ M_Y)ᵗ d)_γ`, for `tr r(x) =
∑_β (M_X d)_β τ_β(x)` and `tr (l(y) ê_γ) = d_γ ∑_β M_Y[β, γ] τ_β(y)`. -/
theorem trace_balanced_right (RX : κ → Matrix X X 𝕜) (LY : κ → Matrix Y Y 𝕜) (e : α → Matrix Y Y 𝕜)
    (t t' : κ → ℓ → 𝕜) (hsep : ∀ β β', ∑ k, t k β * t' k β' = if β = β' then 1 else 0)
    (MX MY : Matrix ℓ α 𝕜) (d : α → 𝕜)
    (hX : ∀ k, (RX k).trace = ∑ β, (MX *ᵥ d) β * t k β)
    (hY : ∀ a k, (LY k * e a).trace = d a * ∑ β, MY β a * t' k β) (a : α) :
    ((∑ k, RX k ⊗ₖ LY k) * ((1 : Matrix X X 𝕜) ⊗ₖ e a)).trace = d a * ((MXᵀ * MY)ᵀ *ᵥ d) a := by
  rw [trace_sum_mul_one_kron]
  simp only [hX, hY]
  have e1 : ∀ k, (∑ β, (MX *ᵥ d) β * t k β) * (d a * ∑ β, MY β a * t' k β) =
      d a * ((∑ β, (MX *ᵥ d) β * t k β) * ∑ β, MY β a * t' k β) := fun k => by ring
  simp only [e1, ← Finset.mul_sum, sum_sep t t' hsep]
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun β _ => mul_comm _ _

end Balanced

section Reader

variable {𝕜 : Type} [Field 𝕜] {α ℓ ℓ' κ X Y Λ : Type} [Fintype α] [DecidableEq α] [Fintype ℓ] [DecidableEq ℓ]
  [Fintype ℓ'] [Fintype κ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Λ] [DecidableEq Λ]

/-- **The left cut trace of the reader onto `S_i^v ⊗_(L_i) φ S_j`** (Lemma 15.17): the balancing
projection over `L_i`, with `S_i^v` of multiplicity matrix `M_i` and `φ S_j` of multiplicity matrix `U M_j`, and the
multiplicities of the two rows, has `tr (l(z) Θ) = d_B tr (L_P L_z)` for central `z = ∑ c_α e_α`. -/
theorem trace_reader_left (RX : κ → Matrix X X 𝕜) (LY : κ → Matrix Y Y 𝕜) (e : α → Matrix X X 𝕜)
    (E : α → Matrix Λ Λ 𝕜) (d : α → 𝕜) (hE : ∀ a b, E a * E b = if a = b then E a else 0)
    (htr : ∀ a, (E a).trace = d a * d a)
    (t t' : κ → ℓ → 𝕜) (hsep : ∀ β β', ∑ k, t k β * t' k β' = if β = β' then 1 else 0)
    (Mi : Matrix ℓ α 𝕜) (Mj : Matrix ℓ' α 𝕜) (U : Matrix ℓ ℓ' 𝕜) (di : ℓ → 𝕜) (dj : ℓ' → 𝕜) (p : α → 𝕜)
    {b ρ : 𝕜} (hρ : ρ ≠ 0) (hj : Mj *ᵥ d = (b / ρ) • dj) (hU : U *ᵥ dj = di) (hi : Miᵀ *ᵥ di = ρ • (p * d))
    (hX : ∀ a k, (e a * RX k).trace = d a * ∑ β, Mi β a * t k β)
    (hY : ∀ k, (LY k).trace = ∑ β, ((U * Mj) *ᵥ d) β * t' k β) (c : α → 𝕜) :
    ((∑ a, c a • (e a ⊗ₖ (1 : Matrix Y Y 𝕜))) * ∑ k, RX k ⊗ₖ LY k).trace =
      b * ((∑ a, p a • E a) * ∑ a, c a • E a).trace := by
  refine trace_leftCut_eq (∑ k, RX k ⊗ₖ LY k) (fun a => e a ⊗ₖ (1 : Matrix Y Y 𝕜)) E d hE htr Mi Mj U di dj p hρ
    hj hU hi (fun a => ?_) c
  rw [trace_balanced_left RX LY e t t' hsep Mi (U * Mj) d hX hY a, Matrix.mul_assoc]

omit [DecidableEq Y] in
/-- **The right cut trace of the reader onto `S_i^v ⊗_(L_i) φ S_j`**: `tr (Θ r(z)) = d_B tr (L_Q L_z)`. -/
theorem trace_reader_right (RX : κ → Matrix X X 𝕜) (LY : κ → Matrix Y Y 𝕜) (e : α → Matrix Y Y 𝕜)
    (E : α → Matrix Λ Λ 𝕜) (d : α → 𝕜) (hE : ∀ a b, E a * E b = if a = b then E a else 0)
    (htr : ∀ a, (E a).trace = d a * d a)
    (t t' : κ → ℓ → 𝕜) (hsep : ∀ β β', ∑ k, t k β * t' k β' = if β = β' then 1 else 0)
    (Mi : Matrix ℓ α 𝕜) (Mj : Matrix ℓ' α 𝕜) (U : Matrix ℓ ℓ' 𝕜) (di : ℓ → 𝕜) (dj : ℓ' → 𝕜) (q : α → 𝕜)
    {b ρ : 𝕜} (hρ : ρ ≠ 0) (hi : Mi *ᵥ d = (b / ρ) • di) (hU : Uᵀ *ᵥ di = dj) (hj : Mjᵀ *ᵥ dj = ρ • (q * d))
    (hX : ∀ k, (RX k).trace = ∑ β, (Mi *ᵥ d) β * t k β)
    (hY : ∀ a k, (LY k * e a).trace = d a * ∑ β, (U * Mj) β a * t' k β) (c : α → 𝕜) :
    ((∑ k, RX k ⊗ₖ LY k) * ∑ a, c a • ((1 : Matrix X X 𝕜) ⊗ₖ e a)).trace =
      b * ((∑ a, q a • E a) * ∑ a, c a • E a).trace := by
  refine trace_rightCut_eq (∑ k, RX k ⊗ₖ LY k) (fun a => (1 : Matrix X X 𝕜) ⊗ₖ e a) E d hE htr Mi Mj U di dj q hρ
    hi hU hj (fun a => ?_) c
  rw [trace_balanced_right RX LY e t t' hsep Mi (U * Mj) d hX hY a, Matrix.mul_assoc]

end Reader

section Multiplicities

variable {𝕜 : Type} [Field 𝕜] {α ℓ : Type} [Fintype α] [Fintype ℓ]

end Multiplicities

end SymPlGH.Evaluation.Odd.Record
