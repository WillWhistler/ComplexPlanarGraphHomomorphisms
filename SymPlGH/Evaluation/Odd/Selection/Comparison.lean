module

public import SymPlGH.Evaluation.Odd.Selection.LoopUnits
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The comparison code J (Lemma 15.17)

Lemma 15.17 (on the pair `C ⊗ C` one imposes simultaneously that the two grades add to zero, that both ends of
the first letter carry one position `i` of `Z` and both ends of the second one position `j`, and the projection onto
the crossed commutants `L`; the range `J`, with `J_(ij)` the sum over `g` in `H_i ∩ H_j` of
`L_(ig) ⊗_(L_(i0)) L_(j,-g)`,
is an even braided-commutative special dagger Frobenius algebra).

The pair `C ⊗ C` acts on `S^v ⊗ S`, the first letter by its right action on `S^v` (the transpose)
and the second by its left action on `S`: `x ⊗ y ↦ xᵀ ⊗ y` in `Matrix (ι × ι) (ι × ι) ℂ`. The
three conditions of Lemma 15.17 cut out the elements `xᵀ ⊗ y` with `x ∈ L_{ag}`, `y ∈ L_{b,-g}`
(grades adding to zero, positions `a`, `b` at both ends, crossed commutants), and `L_{a0} = ℂ p_a`
so the balanced products are plain ones. In these coordinates the product,
`(x₁, y₁)(x₂, y₂) = (x₂ x₁, y₁ y₂)`, is the matrix product:
`(x₁ᵀ ⊗ y₁)(x₂ᵀ ⊗ y₂) = (x₂ x₁)ᵀ ⊗ (y₁ y₂)` (`pairOp_mul`).

* `MatchingCutAlgebra.comparison`: J as a commutative star subalgebra of
  `Matrix (ι × ι) (ι × ι) ℂ` (`comparison_comm`); its generators are `pairGenerators`.
* `pairUnit a b g = (u_{ag})ᵀ ⊗ u_{b,-g}`: for `g ∈ H` these are unitaries of the component
  `Y_{ab} = p_a S^v ⊗ p_b S` (`pairUnit_gram`), orthogonal with squared norm `(Tr p)²`
  (`trace_pairUnit`), multiplying by `t_g t_h ∝ t_{g+h}` (`pairUnit_mul`), and they span the
  component `J_{ab}` (`mem_component_iff`), which has dimension `n = |H|`
  (`pairUnit_linearIndependent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators Kronecker

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

/-- The Kronecker product distributes over finite sums in the first factor. -/
theorem sum_kronecker' {κ : Type} (s : Finset κ) (f : κ → Matrix A.ι A.ι ℂ) (y : Matrix A.ι A.ι ℂ) :
    (∑ k ∈ s, f k) ⊗ₖ y = ∑ k ∈ s, f k ⊗ₖ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, add_kronecker, ih, Finset.sum_insert hk]

/-- The Kronecker product distributes over finite sums in the second factor. -/
theorem kronecker_sum' {κ : Type} (s : Finset κ) (f : κ → Matrix A.ι A.ι ℂ) (y : Matrix A.ι A.ι ℂ) :
    y ⊗ₖ (∑ k ∈ s, f k) = ∑ k ∈ s, y ⊗ₖ f k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, kronecker_add, ih, Finset.sum_insert hk]

variable {A}

/-- Pair operators `xᵀ ⊗ x'` multiply with the first factor reversed. -/
theorem pairOp_mul (x x' y y' : Matrix A.ι A.ι ℂ) :
    (xᵀ ⊗ₖ x') * (yᵀ ⊗ₖ y') = (y * x)ᵀ ⊗ₖ (x' * y') := by
  rw [← mul_kronecker_mul, transpose_mul]

/-- The adjoint of a pair operator is the pair operator of the adjoints. -/
theorem pairOp_star (x x' : Matrix A.ι A.ι ℂ) : (xᵀ ⊗ₖ x')ᴴ = (xᴴ)ᵀ ⊗ₖ x'ᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_transpose_eq_transpose_conjTranspose]

/-- Loops of distinct blocks multiply to zero. -/
theorem loop_mul_eq_zero {a c : Fin A.vacuumChart.r} {g h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hy : y ∈ A.loop c h) (hx : x ∈ A.loop a g) (hca : c ≠ a) : y * x = 0 := by
  rw [← loop_right hy, ← loop_left hx, mul_assoc, ← mul_assoc (A.blockUnit c),
    A.blockUnit_orth hca, zero_mul, mul_zero]

variable (A)

/-- The generators `xᵀ ⊗ x'` of J: `x ∈ L_{ag}`, `x' ∈ L_{b,-g}`. -/
def pairGenerators : Set (Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) :=
  {M | ∃ (a b : Fin A.vacuumChart.r) (g : A.G) (x x' : Matrix A.ι A.ι ℂ),
    x ∈ A.loop a g ∧ x' ∈ A.loop b (-g) ∧ M = xᵀ ⊗ₖ x'}

variable {A}

/-- Products of pair generators are pair generators or zero. -/
theorem pairGenerators_mul {M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ A.pairGenerators)
    (hN : N ∈ A.pairGenerators) : M * N ∈ A.pairGenerators ∨ M * N = 0 := by
  obtain ⟨a, b, g, x, x', hx, hx', rfl⟩ := hM
  obtain ⟨c, e, h, y, y', hy, hy', rfl⟩ := hN
  rw [pairOp_mul]
  by_cases hca : c = a
  · subst hca
    by_cases hbe : b = e
    · subst hbe
      left
      refine ⟨c, b, h + g, y * x, x' * y', loop_mul_mem hy hx, ?_, rfl⟩
      have := loop_mul_mem hx' hy'
      rwa [← neg_add_rev] at this
    · right; rw [loop_mul_eq_zero hx' hy' hbe, kronecker_zero]
  · right; rw [loop_mul_eq_zero hy hx hca, transpose_zero, zero_kronecker]

/-- Generators of J commute: the commutation scalars of the two letters cancel. -/
theorem pairGenerators_comm (hfac : A.Factor) {M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ A.pairGenerators)
    (hN : N ∈ A.pairGenerators) : M * N = N * M := by
  obtain ⟨a, b, g, x, x', hx, hx', rfl⟩ := hM
  obtain ⟨c, e, h, y, y', hy, hy', rfl⟩ := hN
  rw [pairOp_mul, pairOp_mul]
  by_cases hca : c = a
  · subst hca
    by_cases hbe : b = e
    · subst hbe
      by_cases z : x = 0 ∨ y = 0 ∨ x' = 0 ∨ y' = 0
      · rcases z with z | z | z | z <;> simp [z]
      · push Not at z
        obtain ⟨β, β', h1, h2, h3⟩ := loops_commutation hfac hx hy hx' hy' z.1 z.2.1 z.2.2.1 z.2.2.2
        rw [h1, h2, transpose_smul, smul_kronecker, kronecker_smul, smul_smul, h3,
          one_smul]
    · rw [loop_mul_eq_zero hx' hy' hbe, loop_mul_eq_zero hy' hx' (Ne.symm hbe), kronecker_zero,
        kronecker_zero]
  · rw [loop_mul_eq_zero hy hx hca, loop_mul_eq_zero hx hy (Ne.symm hca), transpose_zero,
      zero_kronecker, zero_kronecker]

/-- Adjoints of pair generators are pair generators. -/
theorem pairGenerators_star {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ A.pairGenerators) :
    Mᴴ ∈ A.pairGenerators := by
  obtain ⟨a, b, g, x, x', hx, hx', rfl⟩ := hM
  exact ⟨a, b, -g, xᴴ, x'ᴴ, loop_star_mem hx, loop_star_mem hx', pairOp_star x x'⟩

/-- Each block unit is a grade zero loop of its block. -/
theorem blockUnit_mem_loop (a : Fin A.vacuumChart.r) : A.blockUnit a ∈ A.loop a 0 :=
  ⟨A.blockUnit_mem a, by rw [A.blockUnit_idem, A.blockUnit_idem], commutes_blockUnit a⟩

/-- The identity lies in the span of the pair generators. -/
theorem one_mem_span_pairGenerators : (1 : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) ∈
    Submodule.span ℂ A.pairGenerators := by
  have e : (1 : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) =
      ∑ a, ∑ b, (A.blockUnit a)ᵀ ⊗ₖ A.blockUnit b := by
    calc (1 : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) = (1 : Matrix A.ι A.ι ℂ)ᵀ ⊗ₖ (1 : Matrix A.ι A.ι ℂ) := by
          rw [transpose_one, one_kronecker_one]
      _ = (∑ a, A.blockUnit a)ᵀ ⊗ₖ (∑ b, A.blockUnit b) := by rw [A.sum_blockUnit]
      _ = _ := by
          rw [transpose_sum, A.sum_kronecker']
          exact Finset.sum_congr rfl fun a _ => A.kronecker_sum' _ _ _
  rw [e]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.subset_span ?_
  exact ⟨a, b, 0, A.blockUnit a, A.blockUnit b, blockUnit_mem_loop a,
    by rw [neg_zero]; exact blockUnit_mem_loop b, rfl⟩

/-- The span of the pair generators is closed under products. -/
theorem span_mul_mem {M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ}
    (hM : M ∈ Submodule.span ℂ A.pairGenerators) (hN : N ∈ Submodule.span ℂ A.pairGenerators) :
    M * N ∈ Submodule.span ℂ A.pairGenerators := by
  induction hM using Submodule.span_induction with
  | mem M hM =>
    induction hN using Submodule.span_induction with
    | mem N hN =>
      rcases pairGenerators_mul hM hN with h | h
      · exact Submodule.subset_span h
      · rw [h]; exact Submodule.zero_mem _
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul t x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ t hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul t x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ t hx

/-- The span of the pair generators is closed under adjoints. -/
theorem span_star_mem {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ}
    (hM : M ∈ Submodule.span ℂ A.pairGenerators) : Mᴴ ∈ Submodule.span ℂ A.pairGenerators := by
  induction hM using Submodule.span_induction with
  | mem M hM => exact Submodule.subset_span (pairGenerators_star hM)
  | zero => rw [conjTranspose_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [conjTranspose_add]; exact Submodule.add_mem _ hx hy
  | smul t x _ hx => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ hx

variable (A)

/-- **(Lemma 15.17).** The comparison code J as a star subalgebra of the operators on `S^v ⊗ S`. -/
def comparison : StarSubalgebra ℂ (Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) where
  carrier := Submodule.span ℂ A.pairGenerators
  mul_mem' hM hN := span_mul_mem hM hN
  one_mem' := one_mem_span_pairGenerators
  add_mem' hM hN := Submodule.add_mem _ hM hN
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' t := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ t one_mem_span_pairGenerators
  star_mem' hM := span_star_mem hM

variable {A}

/-- **(Lemma 15.17).** J is commutative. -/
theorem comparison_comm (hfac : A.Factor) {M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ A.comparison)
    (hN : N ∈ A.comparison) : M * N = N * M := by
  change M ∈ Submodule.span ℂ A.pairGenerators at hM
  change N ∈ Submodule.span ℂ A.pairGenerators at hN
  induction hM using Submodule.span_induction with
  | mem M hM =>
    induction hN using Submodule.span_induction with
    | mem N hN => exact pairGenerators_comm hfac hM hN
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
    | smul t x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
  | smul t x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx]

/-! ### The components `J_{ab}` -/

variable (A)

/-- The unitary generator `t_g = (u_{ag})ᵀ ⊗ u_{b,-g}` of `J_{ab}`. -/
def pairUnit (a b : Fin A.vacuumChart.r) (g : A.G) : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ :=
  (A.loopUnit a g)ᵀ ⊗ₖ A.loopUnit b (-g)

/-- The unit `1_{ab} = p_aᵀ ⊗ p_b` of `J_{ab}`, the projection onto `Y_{ab}`. -/
def pairBlock (a b : Fin A.vacuumChart.r) : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ :=
  (A.blockUnit a)ᵀ ⊗ₖ A.blockUnit b

/-- The component `J_{ab}`. -/
def component (a b : Fin A.vacuumChart.r) : Submodule ℂ (Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) :=
  Submodule.span ℂ {M | ∃ (g : A.G) (x x' : Matrix A.ι A.ι ℂ),
    x ∈ A.loop a g ∧ x' ∈ A.loop b (-g) ∧ M = xᵀ ⊗ₖ x'}

variable {A}

/-- Each pair unit is a pair generator. -/
theorem pairUnit_mem_pairGenerators (a b : Fin A.vacuumChart.r) (g : A.G) :
    A.pairUnit a b g ∈ A.pairGenerators :=
  ⟨a, b, g, _, _, loopUnit_mem a g, loopUnit_mem b (-g), rfl⟩

/-- The pair units lie in the comparison code. -/
theorem pairUnit_mem (a b : Fin A.vacuumChart.r) (g : A.G) : A.pairUnit a b g ∈ A.comparison :=
  Submodule.subset_span (pairUnit_mem_pairGenerators a b g)

/-- A grade fixing a block has its negative fixing the block. -/
theorem stab_neg {a : Fin A.vacuumChart.r} {g : A.G} (h : A.blockMove g a = a) :
    A.blockMove (-g) a = a := by
  conv_lhs => rw [← h]
  rw [blockMove_add, neg_add_cancel, blockMove_zero]

/-- `t_gᴴ t_g = t_g t_gᴴ = 1_{ab}` for `g ∈ H`. -/
theorem pairUnit_gram (hfac : A.Factor) {a b : Fin A.vacuumChart.r} {g : A.G} (h : A.blockMove g a = a) :
    (A.pairUnit a b g)ᴴ * A.pairUnit a b g = A.pairBlock a b ∧
      A.pairUnit a b g * (A.pairUnit a b g)ᴴ = A.pairBlock a b := by
  have hb : A.blockMove (-g) b = b := stab_neg ((stab_iff hfac g a b).mp h)
  obtain ⟨_, u1, u2⟩ := loopUnit_spec h
  obtain ⟨_, v1, v2⟩ := loopUnit_spec hb
  refine ⟨?_, ?_⟩
  · rw [pairUnit, pairOp_star, pairOp_mul, u2, v1]; rfl
  · rw [pairUnit, pairOp_star, pairOp_mul, u1, v2]; rfl

/-- The `t_g`, `g ∈ H`, are orthogonal with squared norm `(Tr p_a)(Tr p_b)`. -/
theorem trace_pairUnit (hfac : A.Factor) (a b : Fin A.vacuumChart.r) {g h : A.G} (hg : A.blockMove g a = a)
    (hh : A.blockMove h a = a) :
    ((A.pairUnit a b g)ᴴ * A.pairUnit a b h).trace =
      if g = h then (A.blockUnit a).trace * (A.blockUnit b).trace else 0 := by
  split_ifs with e
  · subst e; rw [(pairUnit_gram hfac hg).1, pairBlock, trace_kronecker, trace_transpose]
  · simp only [pairUnit]
    rw [pairOp_star, pairOp_mul, trace_kronecker, trace_transpose, trace_mul_comm,
      A.orthogonal e (loopUnit_mem a g).1 (loopUnit_mem a h).1, zero_mul]

/-- **(Lemma 15.17).** The component `J_{ab}` is spanned by the `t_g`, `g ∈ H`. -/
theorem mem_component_iff (a b : Fin A.vacuumChart.r) (M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) :
    M ∈ A.component a b ↔ ∃ c : A.G → ℂ, M = ∑ g, c g • A.pairUnit a b g := by
  constructor
  · intro hM
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨g, x, x', hx, hx', rfl⟩ := hM
      obtain ⟨s, rfl⟩ := loop_eq_smul_loopUnit hx
      obtain ⟨s', rfl⟩ := loop_eq_smul_loopUnit hx'
      refine ⟨Pi.single g (s * s'), ?_⟩
      rw [Finset.sum_eq_single g]
      · rw [Pi.single_eq_same, pairUnit, transpose_smul, smul_kronecker, kronecker_smul, smul_smul]
      · intro h _ hh; rw [Pi.single_eq_of_ne hh, zero_smul]
      · simp
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, rfl⟩ := hx
      obtain ⟨c', rfl⟩ := hy
      exact ⟨c + c', by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
    | smul t x _ hx =>
      obtain ⟨c, rfl⟩ := hx
      exact ⟨t • c, by simp only [Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]⟩
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨g, _, _, loopUnit_mem a g, loopUnit_mem b (-g), rfl⟩)

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection
