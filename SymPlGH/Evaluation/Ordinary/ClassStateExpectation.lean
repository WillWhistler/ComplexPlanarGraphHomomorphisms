module

public import SymPlGH.Evaluation.Ordinary.ClassStatePassage
public import SymPlGH.Core.NormalizedKrausChannel

/-!
# The neutral passage of a state on the even pair: the channel

See Section 17. The blocks `W_a` of `W = c (1 ⊗ t)` are the Kraus
operators of the channel `Φ(X) = Σ_a W_a X W_a*` (`stateChannel`). It is unital and trace
preserving (`stateChannel_forward`, `stateChannel_backward`), it fixes `η η*` in both directions
(`stateChannel_uniform`, `stateChannel_uniform_adj`), and the identity lies in the span of its Kraus
operators when `Σ t ≠ 0` (`stateKraus_identity`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Evaluation.Parity ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (D : TriangleData n)

/-- The sums of the four-cycle over its second output: `Σ_e' R((d, e'), (a, b)) = [d = b]`. -/
theorem four_sum_out₂ (d a b : Fin n) :
    ∑ e', fourCycle D (d, e') (a, b) = if d = b then 1 else 0 := by
  have hn := D.n_ne_zero
  have e : ∀ e', fourCycle D (d, e') (a, b) =
      (D.H a b * star (D.H d a) / n) * (D.H d e' * star (D.H b e')) := fun e' => by
    simp only [fourCycle]
    rw [D.symmetric e' b]
    ring
  simp only [e, ← Finset.mul_sum, H_rows']
  split_ifs with h
  · subst h
    rw [D.symmetric a d]
    field_simp
    linear_combination D.entry_unit d a
  · simp

/-- The pair cable summed over the outgoing strand index. -/
theorem pairCable_sum_out₂ (y₁ y₂ e x₁ x₂ : Fin n) :
    ∑ e', pairCable D ((y₁, y₂), e') (e, (x₁, x₂)) = if y₁ = x₁ ∧ y₂ = x₂ then 1 else 0 := by
  simp only [pairCable]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, four_sum_out₂, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_irrel, Finset.sum_const_zero, four_sum_out₂]
  split_ifs <;> simp_all

/-- **The unit flip of `W` at its output**: `Σ_i W((a, i), j) = t_a`. -/
theorem stateW_anchor_out (t : Fin n × Fin n → ℂ) (y : Fin n × Fin n) (e : Fin n) :
    ∑ e', stateW D t (y, e') e = t y := by
  obtain ⟨y₁, y₂⟩ := y
  simp only [stateW]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, Fintype.sum_prod_type]
  simp only [pairCable_sum_out₂, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The Kraus family of the passage of a state: `adjacentKraus (stateKraus t) a = W_a`. -/
def stateKraus (t : Fin n × Fin n → ℂ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  fun p a => stateW D t (a, p.2) p.1

/-- The Kraus operators of the state channel have entries given by the state passage `stateW`. -/
theorem stateKraus_apply (t : Fin n × Fin n → ℂ) (a : Fin n × Fin n) (i j : Fin n) :
    adjacentKraus (stateKraus D t) a i j = stateW D t (a, i) j := rfl

/-- **The channel of the passage of a state**: `Φ(X) = Σ_a W_a X W_a*`. -/
def stateChannel (t : Fin n × Fin n → ℂ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  normalizedGramChannel (stateKraus D t) 1

/-- For a unit state, the state channel fixes the identity. -/
theorem stateChannel_forward {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    stateChannel D t *ᵥ entries (1 : Matrix (Fin n) (Fin n) ℂ) = entries 1 := by
  apply normalizedGramChannel_identity _ one_pos
  ext i i'
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, stateKraus_apply,
    Nat.cast_one, one_smul]
  rw [stateW_unital D ht i i', Matrix.one_apply]

/-- For a unit state, the adjoint of the state channel fixes the identity. -/
theorem stateChannel_backward {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    (stateChannel D t)ᴴ *ᵥ entries (1 : Matrix (Fin n) (Fin n) ℂ) = entries 1 := by
  apply normalizedGramChannel_adjoint_identity _ one_pos
  ext j j'
  have h := congrFun (congrFun (stateW_isometry D ht) j) j'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, stateKraus_apply,
    Nat.cast_one, one_smul, Fintype.sum_prod_type]
  rw [← h]


/-- **The channel fixes `η η*`.** -/
theorem stateChannel_uniform {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    stateChannel D t *ᵥ (fun _ => 1) = fun _ => 1 := by
  have hJ : (fun _ : Fin n × Fin n => (1 : ℂ)) =
      entries (Matrix.of fun _ _ => (1 : ℂ) : Matrix (Fin n) (Fin n) ℂ) := rfl
  rw [hJ, stateChannel, normalizedGramChannel_kraus]
  funext p
  obtain ⟨i, i'⟩ := p
  simp only [entries, Matrix.of_apply, Nat.cast_one, inv_one, one_smul, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, stateKraus_apply, one_mul]
  have e : ∀ a : Fin n × Fin n, ∑ j, stateW D t (a, i) j * ∑ j', star (stateW D t (a, i') j') =
      star (t a) * t a := fun a => by
    rw [← Finset.sum_mul, stateW_anchor, ← star_sum, stateW_anchor, mul_comm]
  simp only [e]
  exact ht

/-- **The trace-dual channel fixes `η η*`.** -/
theorem stateChannel_uniform_adj {t : Fin n × Fin n → ℂ} (ht : ∑ x, star (t x) * t x = 1) :
    (stateChannel D t)ᴴ *ᵥ (fun _ => 1) = fun _ => 1 := by
  have hJ : (fun _ : Fin n × Fin n => (1 : ℂ)) =
      entries (Matrix.of fun _ _ => (1 : ℂ) : Matrix (Fin n) (Fin n) ℂ) := rfl
  rw [hJ, stateChannel, normalizedGramChannel_adjoint, normalizedGramChannel_kraus]
  funext p
  obtain ⟨j, j'⟩ := p
  simp only [entries, Matrix.of_apply, Nat.cast_one, inv_one, one_smul, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, adjacentKraus_adjointAdjacentFactor, stateKraus_apply, one_mul,
    star_star]
  have e : ∀ a : Fin n × Fin n, ∑ i, star (stateW D t (a, i) j) * ∑ i', stateW D t (a, i') j' =
      star (t a) * t a := fun a => by
    rw [← Finset.sum_mul, ← star_sum, stateW_anchor_out, stateW_anchor_out]
  simp only [e]
  exact ht

/-- **The identity lies in the span of the Kraus operators** when `Σ t ≠ 0`. -/
theorem stateKraus_identity (t : Fin n × Fin n → ℂ) (hs : ∑ x, t x ≠ 0) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Submodule.span ℂ (Set.range (adjacentKraus (stateKraus D t))) := by
  have hsum : ∑ a, adjacentKraus (stateKraus D t) a = (∑ x, t x) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, stateKraus_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [stateW_sum]
    simp only [mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
  have hmem : (∑ x, t x) • (1 : Matrix (Fin n) (Fin n) ℂ) ∈
      Submodule.span ℂ (Set.range (adjacentKraus (stateKraus D t))) := by
    rw [← hsum]
    exact Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨a, rfl⟩
  have := Submodule.smul_mem _ (∑ x, t x)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at this


end SymPlGH.Evaluation.Ordinary
