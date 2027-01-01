module

public import SymPlGH.Evaluation.Odd.Matching.GroupLines

/-!
# Products of the unitaries of lines of a subalgebra lie on lines

Lemma 15.21 (exactly one `c` occurs at each `(a,b)`, written
`c=ab`), for a factor `X ⊂ M_n` rather than the whole matrix algebra: keeping `ν` separate proves this
step for a unital matrix subalgebra with the inherited trace inner product, ordinary
product and unit, whenever the indicated diagrams are actual.

Let `v_a` be unitaries of `M_n`, pairwise orthogonal with `Tr(v_a^* v_b) = n [a = b]`, whose span
`X` contains the products `v_a v_c`. For `x = v_a v_c ∈ X`, Parseval in the orthogonal basis gives
`∑_b |Tr(v_b^* x)|² = n²`, so `∑_b |Tr(v_b^* x)|⁴ ≤ n⁴` with equality only on one line. If
`∑_{b,c} |Tr(v_b^* v_a v_c)|⁴ = |A| n⁴`, every `v_a v_c` is on a line (`mul_mem_line_sub`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace LabelledProd

open Matrix

variable {n A : Type} [Fintype n] [DecidableEq n] [Fintype A] [DecidableEq A]
  (v : A → Matrix n n ℂ)
  (orth : ∀ a b, trace ((v a)ᴴ * v b) = if a = b then (Fintype.card n : ℂ) else 0)
include orth

/-- Every matrix in the span of the orthogonal family `v` expands with coefficients `tr (v_bᴴ x) /
    n`. -/
theorem sub_expand [Nonempty n] {x : Matrix n n ℂ} (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    x = ∑ b, (trace ((v b)ᴴ * x) / (Fintype.card n : ℂ)) • v b := by
  have hN : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [Matrix.mul_sum, trace_sum]
  simp only [Matrix.mul_smul, trace_smul, orth, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  field_simp

/-- Parseval identity for the span of the orthogonal family `v`: the sum of `|tr (v_bᴴ x)|²` is `n`
    times `tr (xᴴ x)`. -/
theorem sub_parseval [Nonempty n] {x : Matrix n n ℂ} (hx : x ∈ Submodule.span ℂ (Set.range v)) :
    ∑ b, Complex.normSq (trace ((v b)ᴴ * x)) =
      (Fintype.card n : ℝ) * (trace (xᴴ * x)).re := by
  have hN : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e := sub_expand v orth hx
  have tr : trace (xᴴ * x) = ∑ b, star (trace ((v b)ᴴ * x)) * trace ((v b)ᴴ * x) /
      (Fintype.card n : ℂ) := by
    conv_lhs => rw [e]
    rw [conjTranspose_sum, Matrix.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, ← sub_expand v orth hx]
    rw [star_div₀]
    simp only [smul_eq_mul, star_natCast]
    field_simp
  have : ((∑ b, Complex.normSq (trace ((v b)ᴴ * x)) : ℝ) : ℂ) =
      (Fintype.card n : ℂ) * trace (xᴴ * x) := by
    rw [tr, Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    field_simp
  have h2 := congrArg Complex.re this
  rw [Complex.ofReal_re] at h2
  rw [h2]
  simp

/-- **The products of line unitaries of a subalgebra lie on lines.** -/
theorem mul_mem_line_sub [Nonempty n] (unitary : ∀ a, (v a)ᴴ * v a = 1)
    (closed : ∀ a c, v a * v c ∈ Submodule.span ℂ (Set.range v))
    (four : ∀ a, ∑ c, ∑ b, Complex.normSq (trace ((v b)ᴴ * (v a * v c))) ^ 2 =
      (Fintype.card A : ℝ) * (Fintype.card n : ℝ) ^ 4)
    (a c : A) : ∃ b, ∃ l : ℂ, v a * v c = l • v b := by
  set N : ℝ := (Fintype.card n : ℝ)
  have Npos : 0 < N := by simp only [N]; exact_mod_cast (Fintype.card_pos (α := n))
  have S2 : ∀ c', ∑ b, Complex.normSq (trace ((v b)ᴴ * (v a * v c'))) = N ^ 2 := by
    intro c'
    rw [sub_parseval v orth (closed a c')]
    have : (v a * v c')ᴴ * (v a * v c') = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (v a)ᴴ, unitary a,
        Matrix.one_mul, unitary c']
    rw [this, trace_one]
    simp [N, sq]
  have le4 : ∀ c', ∑ b, Complex.normSq (trace ((v b)ᴴ * (v a * v c'))) ^ 2 ≤ N ^ 4 := by
    intro c'
    have each : ∀ b, Complex.normSq (trace ((v b)ᴴ * (v a * v c'))) ≤ N ^ 2 := fun b => by
      rw [← S2 c']
      exact Finset.single_le_sum (f := fun x => Complex.normSq (trace ((v x)ᴴ * (v a * v c'))))
        (fun x _ => Complex.normSq_nonneg _) (Finset.mem_univ b)
    calc ∑ b, Complex.normSq (trace ((v b)ᴴ * (v a * v c'))) ^ 2
        ≤ ∑ b, N ^ 2 * Complex.normSq (trace ((v b)ᴴ * (v a * v c'))) :=
          Finset.sum_le_sum fun b _ => by
            rw [sq (Complex.normSq _)]
            exact mul_le_mul_of_nonneg_right (each b) (Complex.normSq_nonneg _)
      _ = N ^ 4 := by rw [← Finset.mul_sum, S2 c']; ring
  have eq4 : ∑ b, Complex.normSq (trace ((v b)ᴴ * (v a * v c))) ^ 2 = N ^ 4 := by
    have gap : ∑ c', (N ^ 4 - ∑ b, Complex.normSq (trace ((v b)ᴴ * (v a * v c'))) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, four a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => sub_nonneg.mpr (le4 c')).mp gap c
      (Finset.mem_univ _)
    linarith
  obtain ⟨b, _, others⟩ := Matching.single_of_sum_sq
    (fun b => Complex.normSq (trace ((v b)ᴴ * (v a * v c)))) (N ^ 2)
    (fun _ => Complex.normSq_nonneg _) (S2 c) (by rw [eq4]; ring) (by positivity)
  refine ⟨b, trace ((v b)ᴴ * (v a * v c)) / (Fintype.card n : ℂ), ?_⟩
  conv_lhs => rw [sub_expand v orth (closed a c)]
  rw [Fintype.sum_eq_single b]
  intro b' hb'
  rw [Complex.normSq_eq_zero.mp (others b' hb'), zero_div, zero_smul]

end LabelledProd

end SymPlGH.Evaluation.Odd.Overlap
