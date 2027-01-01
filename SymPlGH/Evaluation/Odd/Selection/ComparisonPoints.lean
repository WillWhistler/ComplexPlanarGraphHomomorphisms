module

public import SymPlGH.Evaluation.Odd.Selection.Comparison
public import SymPlGH.Core.AdjointCompatibleSplitRepresentation
public import SymPlGH.Algebra.Super.MinimalProjections

@[expose] public section

attribute [local simp] Function.swap

/-!
# The points of the comparison code (Lemma 15.17)

Lemma 15.17: `J` is an even braided-commutative special dagger
Frobenius algebra, an even code. Its dimension is `n` at every pair `(i, j)`; the point `λ` of the opened `J` at
`(i, j)` acts by the orthogonal
projection of `Y_(ij)` onto `S_i^v ⊗_(L_i) {}_φ S_j`, the projections of the distinct points sum to `I` on `Y_(ij)`,
and
the `Y_(ij)` sum to `I` on the physical pair (Lemma 15.17).

* `pairBlock_*`: the units `1_{ab} = p_aᵀ ⊗ p_b` of the components are orthogonal projections
  in J with sum `1`, and `1_{ab} J ⊆ J_{ab}`.
* `comparison_gram` (the Gram of Lemma 15.17): in the form `Tr(Xᴴ Y)/((Tr p_a)(Tr p_b))` the
  `t_g`, `g ∈ H`, are an orthonormal basis of `J_{ab}` with `∑_g t_gᴴ t_g = n 1_{ab}`.
* `ComparisonPoints`: the points of J, its minimal projections `P_λ`: hermitian, pairwise
  orthogonal, summing to `1`, spanning J, each a character of J (`M P_λ = c_λ(M) P_λ`), each
  under one `1_{ab}`; `exists_comparisonPoints`.
* `trace_point`: every point has trace `(Tr p_a)(Tr p_b)/n`; all points have one rank.
* `comparisonCode`: J as a COPY code on its points, `e_λ = ρ^{-1/2} P_λ` orthonormal with
  `ρ^{1/2} e_λ e_μ = δ_{λμ} e_λ`, unit `ρ^{-1/2} 1`, spanning J, where `ρ = (Tr p)²/n`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix SymPlGH.CopyPartition
open scoped BigOperators Kronecker ComplexOrder

namespace MatchingCutAlgebra

variable {A : MatchingCutAlgebra}

/-! ### The units of the components -/

/-- The pair blocks lie in the comparison code. -/
theorem pairBlock_mem (a b : Fin A.vacuumChart.r) : A.pairBlock a b ∈ A.comparison :=
  Submodule.subset_span ⟨a, b, 0, _, _, blockUnit_mem_loop a,
    by rw [neg_zero]; exact blockUnit_mem_loop b, rfl⟩

/-- A pair block applied to a pair operator of loops picks out its own pair of blocks. -/
theorem pairBlock_mul_pairOp (a b c e : Fin A.vacuumChart.r) {g : A.G} {x x' : Matrix A.ι A.ι ℂ}
    (hx : x ∈ A.loop c g) (hx' : x' ∈ A.loop e (-g)) :
    A.pairBlock a b * (xᵀ ⊗ₖ x') = if c = a ∧ e = b then xᵀ ⊗ₖ x' else 0 := by
  rw [pairBlock, pairOp_mul]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [loop_right hx, loop_left hx']
  · rcases not_and_or.mp h with h | h
    · rw [loop_mul_eq_zero hx (blockUnit_mem_loop a) h, transpose_zero, zero_kronecker]
    · rw [loop_mul_eq_zero (blockUnit_mem_loop b) hx' (Ne.symm h), kronecker_zero]

/-- A pair block cuts the comparison code into its component. -/
theorem pairBlock_mul_mem_component (a b : Fin A.vacuumChart.r) {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ}
    (hM : M ∈ A.comparison) : A.pairBlock a b * M ∈ A.component a b := by
  change M ∈ Submodule.span ℂ A.pairGenerators at hM
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨c, e, g, x, x', hx, hx', rfl⟩ := hM
    rw [pairBlock_mul_pairOp a b c e hx hx']
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact Submodule.subset_span ⟨g, x, x', hx, hx', rfl⟩
    · exact Submodule.zero_mem _
  | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
  | smul t x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ t hx

/-- The pair blocks are orthogonal idempotents. -/
theorem pairBlock_mul (a b c e : Fin A.vacuumChart.r) :
    A.pairBlock a b * A.pairBlock c e = if a = c ∧ b = e then A.pairBlock a b else 0 := by
  rw [show A.pairBlock c e = (A.blockUnit c)ᵀ ⊗ₖ A.blockUnit e from rfl,
    pairBlock_mul_pairOp a b c e (blockUnit_mem_loop c) (by rw [neg_zero]; exact blockUnit_mem_loop e)]
  by_cases h : a = c ∧ b = e
  · obtain ⟨rfl, rfl⟩ := h; simp [pairBlock]
  · rw [ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), ite_eq_right h]

/-- The pair blocks sum to one. -/
theorem sum_pairBlock : ∑ a, ∑ b, A.pairBlock a b = 1 := by
  calc ∑ a, ∑ b, A.pairBlock a b = (∑ a, A.blockUnit a)ᵀ ⊗ₖ (∑ b, A.blockUnit b) := by
        rw [transpose_sum, A.sum_kronecker']
        exact Finset.sum_congr rfl fun a _ => (A.kronecker_sum' _ _ _).symm
    _ = 1 := by rw [A.sum_blockUnit, transpose_one, one_kronecker_one]

/-- The pair unit of a grade moving the block is zero. -/
theorem pairUnit_eq_zero {a b : Fin A.vacuumChart.r} {g : A.G} (h : A.blockMove g a ≠ a) :
    A.pairUnit a b g = 0 := by
  rw [pairUnit, loopUnit_eq_zero h, transpose_zero, zero_kronecker]

/-- The trace of each block unit is real. -/
theorem trace_blockUnit_real (a : Fin A.vacuumChart.r) :
    star (A.blockUnit a).trace = (A.blockUnit a).trace := by
  rw [trace_blockUnit]; simp

/-- The trace of each block unit is nonzero. -/
theorem trace_blockUnit_ne_zero (a : Fin A.vacuumChart.r) : (A.blockUnit a).trace ≠ 0 := by
  rw [trace_blockUnit]
  exact mul_ne_zero (by exact_mod_cast (A.vacuumChart.m_pos a).ne')
    (by exact_mod_cast (A.vacuumChart.d_pos a).ne')

/-! ### The points -/

variable (A)

/-- The points of J: its minimal projections. -/
structure ComparisonPoints where
  k : ℕ
  P : Fin k → Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ
  mem : ∀ l, P l ∈ A.comparison
  herm : ∀ l, (P l)ᴴ = P l
  mul : ∀ l l', P l * P l' = if l = l' then P l else 0
  ne_zero : ∀ l, P l ≠ 0
  sum : ∑ l, P l = 1
  span : ∀ M ∈ A.comparison, ∃ c : Fin k → ℂ, M = ∑ l, c l • P l

variable {A}

namespace ComparisonPoints

variable (Q : A.ComparisonPoints)

/-- Every element of J acts on a point by a scalar. -/
theorem character {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ A.comparison) (l : Fin Q.k) :
    ∃ μ : ℂ, M * Q.P l = μ • Q.P l := by
  obtain ⟨c, rfl⟩ := Q.span M hM
  refine ⟨c l, ?_⟩
  rw [Finset.sum_mul, Finset.sum_eq_single l]
  · rw [Matrix.smul_mul, Q.mul, ite_eq_left rfl]
  · intro l' _ hl; rw [Matrix.smul_mul, Q.mul, ite_eq_right hl, smul_zero]
  · simp

/-- The points of the comparison code are idempotent. -/
theorem idem (l : Fin Q.k) : Q.P l * Q.P l = Q.P l := by rw [Q.mul, ite_eq_left rfl]

/-- Every point lies under one unit `1_{ab}`. -/
theorem exists_pairBlock (l : Fin Q.k) :
    ∃ a b, A.pairBlock a b * Q.P l = Q.P l := by
  have each (a b : Fin A.vacuumChart.r) :
      A.pairBlock a b * Q.P l = 0 ∨ A.pairBlock a b * Q.P l = Q.P l := by
    obtain ⟨μ, hμ⟩ := Q.character (pairBlock_mem a b) l
    have h2 : A.pairBlock a b * (A.pairBlock a b * Q.P l) = A.pairBlock a b * Q.P l := by
      rw [← mul_assoc, pairBlock_mul, ite_eq_left ⟨rfl, rfl⟩]
    rw [hμ, Matrix.mul_smul, hμ, smul_smul] at h2
    have h3 : (μ * μ - μ) • Q.P l = 0 := by rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · have : μ * (μ - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h4 | h4
      · left; rw [hμ, h4, zero_smul]
      · right; rw [hμ, show μ = 1 by linear_combination h4, one_smul]
    · exact absurd h (Q.ne_zero l)
  by_contra hno
  push Not at hno
  apply Q.ne_zero l
  calc Q.P l = (∑ a, ∑ b, A.pairBlock a b) * Q.P l := by rw [sum_pairBlock, Matrix.one_mul]
    _ = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun b _ => (each a b).resolve_right (hno a b)

/-- **(Lemma 15.17).** Every point of J has trace `(Tr p_a)(Tr p_b)/n` for its pair `(a, b)`:
`n Tr P_λ = (Tr p_a)(Tr p_b)`. -/
theorem trace_point (hfac : A.Factor) (l : Fin Q.k) {a b : Fin A.vacuumChart.r}
    (hab : A.pairBlock a b * Q.P l = Q.P l) :
    ((Finset.univ.filter (fun g => A.blockMove g a = a)).card : ℂ) * (Q.P l).trace =
      (A.blockUnit a).trace * (A.blockUnit b).trace := by
  set F := Finset.univ.filter (fun g => A.blockMove g a = a)
  set R := (A.blockUnit a).trace * (A.blockUnit b).trace with hR
  set P := Q.P l
  have Rreal : star R = R := by
    rw [hR, star_mul', trace_blockUnit_real, trace_blockUnit_real]
  have R0 : R ≠ 0 := mul_ne_zero (trace_blockUnit_ne_zero a) (trace_blockUnit_ne_zero b)
  -- expansion of `P` in the `t_g`
  have hPc : P ∈ A.component a b := by
    have := pairBlock_mul_mem_component a b (Q.mem l); rwa [hab] at this
  obtain ⟨c, hc⟩ := (mem_component_iff a b P).mp hPc
  have hcF : P = ∑ g ∈ F, c g • A.pairUnit a b g := by
    rw [hc, Finset.sum_filter_of_ne]
    intro g _ hg
    by_contra hgF
    apply hg
    rw [pairUnit_eq_zero hgF, smul_zero]
  -- the coefficients
  have coeff (h : A.G) (hh : h ∈ F) : ((A.pairUnit a b h)ᴴ * P).trace = c h * R := by
    rw [hcF, Matrix.mul_sum, trace_sum, Finset.sum_eq_single h]
    · rw [Matrix.mul_smul, trace_smul, trace_pairUnit hfac a b (Finset.mem_filter.mp hh).2
        (Finset.mem_filter.mp hh).2, ite_eq_left rfl, smul_eq_mul]
    · intro g hg hgh
      rw [Matrix.mul_smul, trace_smul, trace_pairUnit hfac a b (Finset.mem_filter.mp hh).2
        (Finset.mem_filter.mp hg).2, ite_eq_right (Ne.symm hgh), smul_zero]
    · intro hh'; exact absurd hh hh'
  -- the character values are unimodular
  have charval (h : A.G) (hh : h ∈ F) :
      ∃ μ : ℂ, star μ * μ = 1 ∧ c h * R = star μ * star P.trace := by
    have hg := (Finset.mem_filter.mp hh).2
    obtain ⟨μ, hμ⟩ := Q.character (pairUnit_mem a b h) l
    have hPh : P = Pᴴ := (Q.herm l).symm
    -- `t_hᴴ P = star μ • P`
    have hstar : (A.pairUnit a b h)ᴴ * P = star μ • P := by
      have := congrArg conjTranspose hμ
      rw [conjTranspose_mul, conjTranspose_smul, ← hPh] at this
      rw [← this]
      exact comparison_comm hfac
        (StarMemClass.star_mem (pairUnit_mem a b h) : star (A.pairUnit a b h) ∈ A.comparison) (Q.mem l)
    refine ⟨μ, ?_, ?_⟩
    · have e : (A.pairUnit a b h)ᴴ * (A.pairUnit a b h * P) = P := by
        rw [← mul_assoc, (pairUnit_gram hfac hg).1, hab]
      rw [hμ, Matrix.mul_smul, hstar, smul_smul] at e
      have e2 : (μ * star μ - 1) • P = 0 := by rw [sub_smul, e, one_smul, sub_self]
      rcases smul_eq_zero.mp e2 with e3 | e3
      · rw [mul_comm]; linear_combination e3
      · exact absurd e3 (Q.ne_zero l)
    · rw [← coeff h hh, hstar, trace_smul, smul_eq_mul]
      congr 1
      have : star P.trace = P.trace := by
        conv_lhs => rw [hPh]
        rw [trace_conjTranspose, star_star]
      rw [this]
  -- `Tr P = Tr(Pᴴ P) = ∑ |c_g|² R`
  have hreal : star P.trace = P.trace := by
    rw [← trace_conjTranspose, Q.herm l]
  have trPP : P.trace = ∑ g ∈ F, star (c g) * c g * R := by
    have e1 : P.trace = (Pᴴ * P).trace := by rw [Q.herm l, Q.idem l]
    rw [e1]
    conv_lhs => rw [hcF]
    rw [conjTranspose_sum, Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, ← hcF, coeff g hg, smul_eq_mul, mul_assoc]
  -- combine
  have each (g : A.G) (hg : g ∈ F) : star (c g) * c g * R * R = star P.trace * P.trace := by
    obtain ⟨μ, hμ1, hμ2⟩ := charval g hg
    have hs : star (c g * R) = star (star μ * star P.trace) := by rw [hμ2]
    rw [star_mul', Rreal, star_mul', star_star, star_star] at hs
    calc star (c g) * c g * R * R = (star (c g) * R) * (c g * R) := by ring
      _ = (μ * P.trace) * (star μ * star P.trace) := by rw [hs, hμ2]
      _ = (star μ * μ) * (star P.trace * P.trace) := by ring
      _ = star P.trace * P.trace := by rw [hμ1, one_mul]
  have total : P.trace * R = (F.card : ℂ) * (P.trace * P.trace) := by
    have e : P.trace * R = ∑ g ∈ F, star (c g) * c g * R * R := by
      conv_lhs => rw [trPP]
      rw [Finset.sum_mul]
    rw [e, Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul, hreal]
  have Pt0 : P.trace ≠ 0 := by
    intro h0
    apply Q.ne_zero l
    apply (trace_conjTranspose_mul_self_eq_zero_iff (A := P)).mp
    rw [Q.herm l, Q.idem l, h0]
  have := mul_left_cancel₀ Pt0 (by rw [total]; ring : P.trace * R = P.trace * ((F.card : ℂ) * P.trace))
  rw [this]

end ComparisonPoints

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
