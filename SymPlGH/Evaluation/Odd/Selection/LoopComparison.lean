module

public import SymPlGH.Evaluation.Odd.Selection.SuperBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# The comparison code J over a system of loops (Lemma 15.17)

Lemma 15.17 (for `g` in `H_i`, `X_(ig) := p_i C_g p_i` and `L_(ig) := L(X_(ig))`; the homogeneous products are
unitary isomorphisms and every `L_(ig)` is an invertible `L_(i0)`-bimodule; `J_(ij)` is the sum over `g` in `H_i ∩ H_j`
of `L_(ig) ⊗_(L_(i0)) L_(j,-g)`, `J` is an algebra, and `|H_i ∩ H_j| = n` for all `(i, j)`, so `H_i = H_j`; `J` is an
actual even braided-commutative special dagger Frobenius algebra of dimension `n` in `ω` at every pair; the projections
of the distinct points sum to `I` on `Y_(ij)`; the mate on the dual pair is obtained by bending through the cup of the
pair).

The comparison code is built from the block units `p_a` of a family `Z : CentralBlocks A` and a
system of loops (`LoopSystem Z`): subspaces `L_{ag} ⊆ p_a C_g p_a`, closed under products and
adjoints, containing `p_a` at `g = 0`, each a line spanned by a unitary `u_{ag}` of `p_a S` for `g`
in the live set `H_a = {g : L_{ag} ≠ 0}` and zero otherwise, with commutation scalars `x y = β y x`,
`y' x' = β' x' y'`, `β β' = 1`. The live set is one subgroup for all blocks (`LoopSystem.live_iff`,
the equality `H_i = H_j` of Lemma 15.17), and it lies in the stabiliser of the blocks
(`LoopSystem.move_of_loop_ne_bot`). For the ungraded blocks the loops are those of
`Loops.lean` (`MatchingCutAlgebra.ungradedLoops`), for the graded blocks the supercommutants of
the graded blocks; for both the live set is the stabiliser (`MatchingCutAlgebra.loop_ne_bot_iff`,
`SuperCutAlgebra.gloop_ne_bot_iff`).

* `LoopSystem.comparison`: J, spanned by `xᵀ ⊗ x'` with `x ∈ L_{ag}`, `x' ∈ L_{b,-g}`; commutative
  (`comparison_comm`).
* `LoopSystem.live`: the live set, one for all blocks (`live_eq`), containing `0` and closed under
  negation.
* `pairUnit a b g = u_{ag}ᵀ ⊗ u_{b,-g}`, unitaries of `Y_{ab}` for `g ∈ H_a` spanning the component
  `J_{ab}` (`mem_component_iff`), orthogonal of squared norm `Tr p_a Tr p_b` (`trace_pairUnit`),
  linearly independent (`pairUnit_linearIndependent`).
* `LoopSystem.Points`: the points of J (its minimal projections), `exists_points`; every point
  lies under exactly one `1_{ab} = p_aᵀ ⊗ p_b` (`existsUnique_pairBlock`, `blockPair`), the points
  under `1_{ab}` sum to it (`sum_points_under`), a point under `1_{ab}` has trace
  `Tr p_a Tr p_b / n` with `n = |H_a|` (`trace_point`), so all points have one trace (`trace_eq`),
  and J is the COPY code on its points (`copyCode`).
* `LoopSystem.pairDual`: the mate `D(M) = σ Mᵀ σ` on the pair, `σ` the exchange of the factors of
  `S^v ⊗ S`; it keeps J (`comparison_pairDual`), carrying `J_{ab}` to `J_{ba}`, so the points carry an
  involution `Points.dualPt` with `P_(dualPt l) = D(P_l)` (`P_dualPt`, `dualPt_dualPt`), exchanging
  the two blocks of the point (`blockPair_dualPt`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace CentralBlocks

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A)

/-- The stabiliser of a block does not depend on the block. -/
theorem stab_iff (hfac : A.Factor) (g : A.G) (a b : Fin Z.r) : Z.move g a = a ↔ Z.move g b = b := by
  have key : ∀ a b : Fin Z.r, Z.move g a = a → Z.move g b = b := by
    intro a b ha
    obtain ⟨k, rfl⟩ := Z.move_surjective hfac a b
    rw [Z.move_add, add_comm, ← Z.move_add, ha]
  exact ⟨key a b, key b a⟩

/-- A grade fixing a block has its negative fixing the block. -/
theorem stab_neg {a : Fin Z.r} {g : A.G} (h : Z.move g a = a) : Z.move (-g) a = a := by
  conv_lhs => rw [← h]
  rw [Z.move_add, neg_add_cancel, Z.move_zero]

/-- `1_{ab} = p_aᵀ ⊗ p_b`, the projection onto `Y_{ab} = p_a S^v ⊗ p_b S`. -/
def pairBlock (a b : Fin Z.r) : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ := (Z.p a)ᵀ ⊗ₖ Z.p b

/-- The pair blocks are orthogonal idempotents. -/
theorem pairBlock_mul (a b c e : Fin Z.r) :
    Z.pairBlock a b * Z.pairBlock c e = if a = c ∧ b = e then Z.pairBlock a b else 0 := by
  rw [pairBlock, pairBlock, MatchingCutAlgebra.pairOp_mul, Z.mul c a, Z.mul b e]
  by_cases h : a = c ∧ b = e
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [ite_eq_right h]
    rcases not_and_or.mp h with h | h
    · rw [ite_eq_right (Ne.symm h), transpose_zero, zero_kronecker]
    · rw [ite_eq_right h, kronecker_zero]

/-- The pair blocks sum to one. -/
theorem sum_pairBlock : ∑ a, ∑ b, Z.pairBlock a b = 1 := by
  calc ∑ a, ∑ b, Z.pairBlock a b = (∑ a, Z.p a)ᵀ ⊗ₖ (∑ b, Z.p b) := by
        rw [transpose_sum, A.sum_kronecker']
        exact Finset.sum_congr rfl fun a _ => (A.kronecker_sum' _ _ _).symm
    _ = 1 := by rw [Z.sum, transpose_one, one_kronecker_one]

end CentralBlocks

/-- **A system of loops on a family of block units** (Lemma 15.17). -/
structure LoopSystem {A : MatchingCutAlgebra} (Z : CentralBlocks A) where
  loop : Fin Z.r → A.G → Submodule ℂ (Matrix A.ι A.ι ℂ)
  left : ∀ {a g x}, x ∈ loop a g → Z.p a * x = x
  right : ∀ {a g x}, x ∈ loop a g → x * Z.p a = x
  part : ∀ {a g x}, x ∈ loop a g → x ∈ A.part g
  mul_mem : ∀ {a g h x y}, x ∈ loop a g → y ∈ loop a h → x * y ∈ loop a (g + h)
  star_mem : ∀ {a g x}, x ∈ loop a g → xᴴ ∈ loop a (-g)
  unit_mem : ∀ a, Z.p a ∈ loop a 0
  /-- The unitary loop `u_{ag}` (zero off the live set). -/
  unit : Fin Z.r → A.G → Matrix A.ι A.ι ℂ
  unit_in : ∀ a g, unit a g ∈ loop a g
  /-- `u_{ag}` is a unitary of `p_a S` wherever `L_{ag} ≠ 0`. -/
  unit_spec : ∀ {a g}, loop a g ≠ ⊥ →
    (unit a g)ᴴ * unit a g = Z.p a ∧ unit a g * (unit a g)ᴴ = Z.p a
  eq_smul : ∀ {a g x}, x ∈ loop a g → ∃ s : ℂ, x = s • unit a g
  /-- The live set `H_a = {g : L_{ag} ≠ 0}` does not depend on the block (Lemma 15.17). -/
  live_iff : ∀ a b g, loop a g ≠ ⊥ ↔ loop b g ≠ ⊥
  commutation : ∀ {a b g h x y x' y'}, x ∈ loop a g → y ∈ loop a h → x' ∈ loop b (-g) →
    y' ∈ loop b (-h) → x ≠ 0 → y ≠ 0 → x' ≠ 0 → y' ≠ 0 →
    ∃ β β' : ℂ, x * y = β • (y * x) ∧ y' * x' = β' • (x' * y') ∧ β * β' = 1

namespace LoopSystem

variable {A : MatchingCutAlgebra} {Z : CentralBlocks A} (S : LoopSystem Z)

/-- The Kronecker product distributes over finite sums in the first factor. -/
theorem sum_kronecker' {κ : Type} (s : Finset κ) (f : κ → Matrix A.ι A.ι ℂ) (y : Matrix A.ι A.ι ℂ) :
    (∑ k ∈ s, f k) ⊗ₖ y = ∑ k ∈ s, f k ⊗ₖ y :=
  SymPlGH.Evaluation.Odd.Selection.MatchingCutAlgebra.sum_kronecker' ..

/-- The Kronecker product distributes over finite sums in the second factor. -/
theorem kronecker_sum' {κ : Type} (s : Finset κ) (f : κ → Matrix A.ι A.ι ℂ) (y : Matrix A.ι A.ι ℂ) :
    y ⊗ₖ (∑ k ∈ s, f k) = ∑ k ∈ s, y ⊗ₖ f k :=
  SymPlGH.Evaluation.Odd.Selection.MatchingCutAlgebra.kronecker_sum' ..

variable {S}

/-- Loops at different blocks multiply to zero. -/
theorem mul_eq_zero_of_ne {a c : Fin Z.r} {g h : A.G} {x y : Matrix A.ι A.ι ℂ}
    (hy : y ∈ S.loop c h) (hx : x ∈ S.loop a g) (hca : c ≠ a) : y * x = 0 := by
  rw [← S.right hy, ← S.left hx, mul_assoc, ← mul_assoc (Z.p c), Z.orth hca, zero_mul, mul_zero]

/-! ### The live set -/

variable (S)

/-- The live set `H_a = {g : L_{ag} ≠ 0}`. -/
def live (a : Fin Z.r) : Finset A.G := by
  classical exact Finset.univ.filter fun g => S.loop a g ≠ ⊥

variable {S}

/-- A grade is live at a block exactly when its loop space is nonzero. -/
theorem mem_live {a : Fin Z.r} {g : A.G} : g ∈ S.live a ↔ S.loop a g ≠ ⊥ := by
  classical
  simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]

variable (S)

/-- The live set does not depend on the block. -/
theorem live_eq (a b : Fin Z.r) : S.live a = S.live b := by
  ext g
  rw [mem_live, mem_live]
  exact S.live_iff a b g

/-- The loop space of grade zero at every block is nonzero. -/
theorem loop_zero_ne_bot (a : Fin Z.r) : S.loop a 0 ≠ ⊥ := by
  intro h
  have := S.unit_mem a
  rw [h] at this
  exact Z.ne_zero a ((Submodule.mem_bot ℂ).mp this)

/-- Grade zero is live at every block. -/
theorem zero_mem_live (a : Fin Z.r) : (0 : A.G) ∈ S.live a := mem_live.mpr (S.loop_zero_ne_bot a)

variable {S}

/-- `u_{ag} ≠ 0` exactly on the live set. -/
theorem unit_ne_zero_iff {a : Fin Z.r} {g : A.G} : S.unit a g ≠ 0 ↔ S.loop a g ≠ ⊥ := by
  constructor
  · intro h hb
    apply h
    have := S.unit_in a g
    rw [hb] at this
    exact (Submodule.mem_bot ℂ).mp this
  · intro h h0
    have := (S.unit_spec h).1
    rw [h0, conjTranspose_zero, zero_mul] at this
    exact Z.ne_zero a this.symm

/-- The loop unit vanishes where the loop space is zero. -/
theorem unit_eq_zero_of_loop_eq_bot {a : Fin Z.r} {g : A.G} (h : S.loop a g = ⊥) :
    S.unit a g = 0 := by
  by_contra h0
  exact unit_ne_zero_iff.mp h0 h

/-- If the loop space at `g` is nonzero, so is the one at `-g`. -/
theorem loop_neg_ne_bot {a : Fin Z.r} {g : A.G} (h : S.loop a g ≠ ⊥) : S.loop a (-g) ≠ ⊥ := by
  intro h'
  apply unit_ne_zero_iff.mpr h
  have := S.star_mem (S.unit_in a g)
  rw [h'] at this
  rw [← conjTranspose_conjTranspose (S.unit a g), (Submodule.mem_bot ℂ).mp this,
    conjTranspose_zero]

/-- The unit of a grade moving the block is zero. -/
theorem unit_eq_zero {a : Fin Z.r} {g : A.G} (h : Z.move g a ≠ a) : S.unit a g = 0 := by
  have hu := S.unit_in a g
  have e1 : S.unit a g * Z.p a = Z.p (Z.move g a) * S.unit a g := by
    rw [(A.split g).mul_eq_theta_mul (Z.central a) (S.part hu), Z.theta_eq]
  rw [S.right hu] at e1
  rw [e1, ← S.left hu, ← mul_assoc, Z.orth h, zero_mul]

variable (S)

/-- The generators `xᵀ ⊗ x'` of J. -/
def pairGenerators : Set (Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) :=
  {M | ∃ (a b : Fin Z.r) (g : A.G) (x x' : Matrix A.ι A.ι ℂ),
    x ∈ S.loop a g ∧ x' ∈ S.loop b (-g) ∧ M = xᵀ ⊗ₖ x'}

variable {S}

/-- Products of pair generators are pair generators or zero. -/
theorem pairGenerators_mul {M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ S.pairGenerators)
    (hN : N ∈ S.pairGenerators) : M * N ∈ S.pairGenerators ∨ M * N = 0 := by
  obtain ⟨a, b, g, x, x', hx, hx', rfl⟩ := hM
  obtain ⟨c, e, h, y, y', hy, hy', rfl⟩ := hN
  rw [MatchingCutAlgebra.pairOp_mul]
  by_cases hca : c = a
  · subst hca
    by_cases hbe : b = e
    · subst hbe
      left
      refine ⟨c, b, h + g, y * x, x' * y', S.mul_mem hy hx, ?_, rfl⟩
      have := S.mul_mem hx' hy'
      rwa [← neg_add_rev] at this
    · right; rw [mul_eq_zero_of_ne hx' hy' hbe, kronecker_zero]
  · right; rw [mul_eq_zero_of_ne hy hx hca, transpose_zero, zero_kronecker]

/-- Pair generators commute. -/
theorem pairGenerators_comm {M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ S.pairGenerators)
    (hN : N ∈ S.pairGenerators) : M * N = N * M := by
  obtain ⟨a, b, g, x, x', hx, hx', rfl⟩ := hM
  obtain ⟨c, e, h, y, y', hy, hy', rfl⟩ := hN
  rw [MatchingCutAlgebra.pairOp_mul, MatchingCutAlgebra.pairOp_mul]
  by_cases hca : c = a
  · subst hca
    by_cases hbe : b = e
    · subst hbe
      by_cases z : x = 0 ∨ y = 0 ∨ x' = 0 ∨ y' = 0
      · rcases z with z | z | z | z <;> simp [z]
      · push Not at z
        obtain ⟨β, β', h1, h2, h3⟩ := S.commutation hx hy hx' hy' z.1 z.2.1 z.2.2.1 z.2.2.2
        rw [h1, h2, transpose_smul, smul_kronecker, kronecker_smul, smul_smul, h3, one_smul]
    · rw [mul_eq_zero_of_ne hx' hy' hbe, mul_eq_zero_of_ne hy' hx' (Ne.symm hbe), kronecker_zero,
        kronecker_zero]
  · rw [mul_eq_zero_of_ne hy hx hca, mul_eq_zero_of_ne hx hy (Ne.symm hca), transpose_zero,
      zero_kronecker, zero_kronecker]

/-- Adjoints of pair generators are pair generators. -/
theorem pairGenerators_star {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ S.pairGenerators) :
    Mᴴ ∈ S.pairGenerators := by
  obtain ⟨a, b, g, x, x', hx, hx', rfl⟩ := hM
  exact ⟨a, b, -g, xᴴ, x'ᴴ, S.star_mem hx, S.star_mem hx', MatchingCutAlgebra.pairOp_star x x'⟩

/-- The identity lies in the span of the pair generators. -/
theorem one_mem_span : (1 : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) ∈ Submodule.span ℂ S.pairGenerators := by
  have e : (1 : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) = ∑ a, ∑ b, (Z.p a)ᵀ ⊗ₖ Z.p b := by
    calc (1 : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) =
          (1 : Matrix A.ι A.ι ℂ)ᵀ ⊗ₖ (1 : Matrix A.ι A.ι ℂ) := by
          rw [transpose_one, one_kronecker_one]
      _ = (∑ a, Z.p a)ᵀ ⊗ₖ (∑ b, Z.p b) := by rw [Z.sum]
      _ = _ := by
          rw [transpose_sum, sum_kronecker']
          exact Finset.sum_congr rfl fun a _ => kronecker_sum' _ _ _
  rw [e]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.subset_span ?_
  exact ⟨a, b, 0, Z.p a, Z.p b, S.unit_mem a, by rw [neg_zero]; exact S.unit_mem b, rfl⟩

/-- The span of the pair generators is closed under products. -/
theorem span_mul_mem {M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ}
    (hM : M ∈ Submodule.span ℂ S.pairGenerators) (hN : N ∈ Submodule.span ℂ S.pairGenerators) :
    M * N ∈ Submodule.span ℂ S.pairGenerators := by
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
    (hM : M ∈ Submodule.span ℂ S.pairGenerators) : Mᴴ ∈ Submodule.span ℂ S.pairGenerators := by
  induction hM using Submodule.span_induction with
  | mem M hM => exact Submodule.subset_span (pairGenerators_star hM)
  | zero => rw [conjTranspose_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [conjTranspose_add]; exact Submodule.add_mem _ hx hy
  | smul t x _ hx => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ hx

variable (S)

/-- **(Lemma 15.17).** The comparison code J. -/
def comparison : StarSubalgebra ℂ (Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) where
  carrier := Submodule.span ℂ S.pairGenerators
  mul_mem' hM hN := span_mul_mem hM hN
  one_mem' := one_mem_span
  add_mem' hM hN := Submodule.add_mem _ hM hN
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' t := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ t one_mem_span
  star_mem' hM := span_star_mem hM

variable {S}

/-- **(Lemma 15.17).** J is commutative. -/
theorem comparison_comm {M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ S.comparison)
    (hN : N ∈ S.comparison) : M * N = N * M := by
  change M ∈ Submodule.span ℂ S.pairGenerators at hM
  change N ∈ Submodule.span ℂ S.pairGenerators at hN
  induction hM using Submodule.span_induction with
  | mem M hM =>
    induction hN using Submodule.span_induction with
    | mem N hN => exact pairGenerators_comm hM hN
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
    | smul t x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
  | smul t x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx]

/-! ### The mate on the dual pair -/

section Mate

variable {ι : Type}

/-- **The mate of an operator on the pair `S^v ⊗ S`** (Lemma 15.17: the mate on the dual pair is
obtained by bending through the cup of the pair): `D(M) = σ Mᵀ σ`, `σ` the exchange of the two
factors, so `D(M)(w, w') = M(σ w', σ w)`. -/
def pairDual (M : Matrix (ι × ι) (ι × ι) ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun w w' => M w'.swap w.swap

/-- Entry formula for the pair dual: swap both index pairs. -/
theorem pairDual_apply (M : Matrix (ι × ι) (ι × ι) ℂ) (w w' : ι × ι) :
    pairDual M w w' = M w'.swap w.swap := rfl

/-- The pair dual is an involution. -/
theorem pairDual_pairDual (M : Matrix (ι × ι) (ι × ι) ℂ) : pairDual (pairDual M) = M := by
  ext w w'
  simp only [pairDual_apply, Prod.swap_swap]

/-- `D(xᵀ ⊗ x') = x'ᵀ ⊗ x`. -/
theorem pairDual_kron (x x' : Matrix ι ι ℂ) : pairDual (xᵀ ⊗ₖ x') = x'ᵀ ⊗ₖ x := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [pairDual_apply, Prod.swap_prod_mk, kroneckerMap_apply, transpose_apply]
  ring

/-- `D` reverses products. -/
theorem pairDual_mul [Fintype ι] (M N : Matrix (ι × ι) (ι × ι) ℂ) :
    pairDual (M * N) = pairDual N * pairDual M := by
  ext w w'
  simp only [pairDual_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun u => by
    rw [Equiv.prodComm_apply, Prod.swap_swap, mul_comm]

/-- The pair dual is additive. -/
theorem pairDual_add (M N : Matrix (ι × ι) (ι × ι) ℂ) :
    pairDual (M + N) = pairDual M + pairDual N := by
  ext w w'
  simp only [pairDual_apply, Matrix.add_apply]

/-- The pair dual is homogeneous. -/
theorem pairDual_smul (t : ℂ) (M : Matrix (ι × ι) (ι × ι) ℂ) : pairDual (t • M) = t • pairDual M := by
  ext w w'
  simp only [pairDual_apply, Matrix.smul_apply]

/-- The pair dual of zero is zero. -/
theorem pairDual_zero : pairDual (0 : Matrix (ι × ι) (ι × ι) ℂ) = 0 := by
  ext w w'
  simp only [pairDual_apply, Matrix.zero_apply]

end Mate

/-- **J is kept by the mate** (Lemma 15.17): `D` carries the generator `xᵀ ⊗ x'` of `J_{ab}` at the
grade `g` to the generator `x'ᵀ ⊗ x` of `J_{ba}` at the grade `-g`. -/
theorem comparison_pairDual {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ S.comparison) :
    pairDual M ∈ S.comparison := by
  change M ∈ Submodule.span ℂ S.pairGenerators at hM
  change pairDual M ∈ Submodule.span ℂ S.pairGenerators
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨a, b, g, x, x', hx, hx', rfl⟩ := hM
    exact Submodule.subset_span
      ⟨b, a, -g, x', x, hx', by rw [neg_neg]; exact hx, pairDual_kron x x'⟩
  | zero => rw [pairDual_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [pairDual_add]; exact Submodule.add_mem _ hx hy
  | smul t x _ hx => rw [pairDual_smul]; exact Submodule.smul_mem _ t hx

/-! ### The components `J_{ab}` -/

variable (S)

/-- `t_g = u_{ag}ᵀ ⊗ u_{b,-g}`. -/
def pairUnit (a b : Fin Z.r) (g : A.G) : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ :=
  (S.unit a g)ᵀ ⊗ₖ S.unit b (-g)

/-- The component `J_{ab}`. -/
def component (a b : Fin Z.r) : Submodule ℂ (Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) :=
  Submodule.span ℂ {M | ∃ (g : A.G) (x x' : Matrix A.ι A.ι ℂ),
    x ∈ S.loop a g ∧ x' ∈ S.loop b (-g) ∧ M = xᵀ ⊗ₖ x'}

variable {S}

/-- The pair units lie in the comparison code. -/
theorem pairUnit_mem (a b : Fin Z.r) (g : A.G) : S.pairUnit a b g ∈ S.comparison :=
  Submodule.subset_span ⟨a, b, g, _, _, S.unit_in a g, S.unit_in b (-g), rfl⟩

/-- At a live grade the pair unit is a partial isometry onto the pair block. -/
theorem pairUnit_gram {a b : Fin Z.r} {g : A.G} (h : S.loop a g ≠ ⊥) :
    (S.pairUnit a b g)ᴴ * S.pairUnit a b g = Z.pairBlock a b ∧
      S.pairUnit a b g * (S.pairUnit a b g)ᴴ = Z.pairBlock a b := by
  have hb : S.loop b (-g) ≠ ⊥ := (S.live_iff a b (-g)).mp (loop_neg_ne_bot h)
  obtain ⟨u1, u2⟩ := S.unit_spec h
  obtain ⟨v1, v2⟩ := S.unit_spec hb
  refine ⟨?_, ?_⟩
  · rw [pairUnit, MatchingCutAlgebra.pairOp_star, MatchingCutAlgebra.pairOp_mul, u2, v1]; rfl
  · rw [pairUnit, MatchingCutAlgebra.pairOp_star, MatchingCutAlgebra.pairOp_mul, u1, v2]; rfl

/-- The trace pairing of pair units at live grades is orthogonal with the product of the block
    traces. -/
theorem trace_pairUnit (a b : Fin Z.r) {g h : A.G} (hg : S.loop a g ≠ ⊥) :
    ((S.pairUnit a b g)ᴴ * S.pairUnit a b h).trace =
      if g = h then (Z.p a).trace * (Z.p b).trace else 0 := by
  split_ifs with e
  · subst e; rw [(pairUnit_gram hg).1, CentralBlocks.pairBlock, trace_kronecker, trace_transpose]
  · simp only [pairUnit]
    rw [MatchingCutAlgebra.pairOp_star, MatchingCutAlgebra.pairOp_mul, trace_kronecker,
      trace_transpose, trace_mul_comm, A.orthogonal e (S.part (S.unit_in a g))
        (S.part (S.unit_in a h)), zero_mul]

/-- The product of the traces of two blocks is nonzero. -/
theorem trace_pairBlock_ne_zero (a b : Fin Z.r) : (Z.p a).trace * (Z.p b).trace ≠ 0 :=
  mul_ne_zero (Z.trace_pos a).ne' (Z.trace_pos b).ne'

/-- **(Lemma 15.17).** `J_{ab}` is spanned by the `t_g`. -/
theorem mem_component_iff (a b : Fin Z.r) (M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) :
    M ∈ S.component a b ↔ ∃ c : A.G → ℂ, M = ∑ g, c g • S.pairUnit a b g := by
  constructor
  · intro hM
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨g, x, x', hx, hx', rfl⟩ := hM
      obtain ⟨s, rfl⟩ := S.eq_smul hx
      obtain ⟨s', rfl⟩ := S.eq_smul hx'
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
      (Submodule.subset_span ⟨g, _, _, S.unit_in a g, S.unit_in b (-g), rfl⟩)

/-- The pair unit of a grade moving the block is zero. -/
theorem pairUnit_eq_zero {a b : Fin Z.r} {g : A.G} (h : Z.move g a ≠ a) : S.pairUnit a b g = 0 := by
  rw [pairUnit, unit_eq_zero h, transpose_zero, zero_kronecker]

/-- The pair unit at a dead grade is zero. -/
theorem pairUnit_eq_zero_of_loop_eq_bot {a b : Fin Z.r} {g : A.G} (h : S.loop a g = ⊥) :
    S.pairUnit a b g = 0 := by
  rw [pairUnit, unit_eq_zero_of_loop_eq_bot h, transpose_zero, zero_kronecker]

/-! ### The units of the components -/

/-- The pair blocks lie in the comparison code. -/
theorem pairBlock_mem (a b : Fin Z.r) : Z.pairBlock a b ∈ S.comparison :=
  Submodule.subset_span ⟨a, b, 0, _, _, S.unit_mem a, by rw [neg_zero]; exact S.unit_mem b, rfl⟩

/-- A pair block applied to a pair operator of loops picks out its own pair of blocks. -/
theorem pairBlock_mul_pairOp (a b c e : Fin Z.r) {g : A.G} {x x' : Matrix A.ι A.ι ℂ}
    (hx : x ∈ S.loop c g) (hx' : x' ∈ S.loop e (-g)) :
    Z.pairBlock a b * (xᵀ ⊗ₖ x') = if c = a ∧ e = b then xᵀ ⊗ₖ x' else 0 := by
  rw [CentralBlocks.pairBlock, MatchingCutAlgebra.pairOp_mul]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [S.right hx, S.left hx']
  · rcases not_and_or.mp h with h | h
    · rw [mul_eq_zero_of_ne hx (S.unit_mem a) h, transpose_zero, zero_kronecker]
    · rw [mul_eq_zero_of_ne (S.unit_mem b) hx' (Ne.symm h), kronecker_zero]

/-- A pair block cuts the comparison code into its component. -/
theorem pairBlock_mul_mem_component (a b : Fin Z.r) {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ}
    (hM : M ∈ S.comparison) : Z.pairBlock a b * M ∈ S.component a b := by
  change M ∈ Submodule.span ℂ S.pairGenerators at hM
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

/-! ### The points -/

variable (S)

/-- The points of J: its minimal projections. -/
structure Points where
  k : ℕ
  P : Fin k → Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ
  mem : ∀ l, P l ∈ S.comparison
  herm : ∀ l, (P l)ᴴ = P l
  mul : ∀ l l', P l * P l' = if l = l' then P l else 0
  ne_zero : ∀ l, P l ≠ 0
  sum : ∑ l, P l = 1
  span : ∀ M ∈ S.comparison, ∃ c : Fin k → ℂ, M = ∑ l, c l • P l

variable {S}

namespace Points

variable (Q : S.Points)

/-- Every element of the comparison code acts on each point by a scalar. -/
theorem character {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ S.comparison) (l : Fin Q.k) :
    ∃ μ : ℂ, M * Q.P l = μ • Q.P l := by
  obtain ⟨c, rfl⟩ := Q.span M hM
  refine ⟨c l, ?_⟩
  rw [Finset.sum_mul, Finset.sum_eq_single l]
  · rw [Matrix.smul_mul, Q.mul, ite_eq_left rfl]
  · intro l' _ hl; rw [Matrix.smul_mul, Q.mul, ite_eq_right hl, smul_zero]
  · simp

/-- The points of the comparison code are idempotent. -/
theorem idem (l : Fin Q.k) : Q.P l * Q.P l = Q.P l := by rw [Q.mul, ite_eq_left rfl]

/-- A point lies under the unit `1_{ab}` or is orthogonal to it. -/
theorem pairBlock_mul_point (a b : Fin Z.r) (l : Fin Q.k) :
    Z.pairBlock a b * Q.P l = 0 ∨ Z.pairBlock a b * Q.P l = Q.P l := by
  obtain ⟨μ, hμ⟩ := Q.character (pairBlock_mem a b) l
  have h2 : Z.pairBlock a b * (Z.pairBlock a b * Q.P l) = Z.pairBlock a b * Q.P l := by
    rw [← mul_assoc, Z.pairBlock_mul, ite_eq_left ⟨rfl, rfl⟩]
  rw [hμ, Matrix.mul_smul, hμ, smul_smul] at h2
  have h3 : (μ * μ - μ) • Q.P l = 0 := by rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h | h
  · have : μ * (μ - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h4 | h4
    · left; rw [hμ, h4, zero_smul]
    · right; rw [hμ, show μ = 1 by linear_combination h4, one_smul]
  · exact absurd h (Q.ne_zero l)

/-- Every point lies under one unit `1_{ab}`. -/
theorem exists_pairBlock (l : Fin Q.k) : ∃ a b, Z.pairBlock a b * Q.P l = Q.P l := by
  by_contra hno
  push Not at hno
  apply Q.ne_zero l
  calc Q.P l = (∑ a, ∑ b, Z.pairBlock a b) * Q.P l := by rw [Z.sum_pairBlock, Matrix.one_mul]
    _ = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun b _ => (Q.pairBlock_mul_point a b l).resolve_right (hno a b)

/-- Every point lies under exactly one unit `1_{ab}`. -/
theorem existsUnique_pairBlock (l : Fin Q.k) :
    ∃! ab : Fin Z.r × Fin Z.r, Z.pairBlock ab.1 ab.2 * Q.P l = Q.P l := by
  obtain ⟨a, b, hab⟩ := Q.exists_pairBlock l
  refine ⟨(a, b), hab, fun ce hce => ?_⟩
  by_contra hne
  apply Q.ne_zero l
  have h1 : Z.pairBlock ce.1 ce.2 * Z.pairBlock a b = 0 := by
    rw [Z.pairBlock_mul, ite_eq_right]
    intro h
    exact hne (Prod.ext h.1 h.2)
  calc Q.P l = Z.pairBlock ce.1 ce.2 * (Z.pairBlock a b * Q.P l) := by rw [hab, hce]
    _ = 0 := by rw [← mul_assoc, h1, Matrix.zero_mul]

/-- The pair of blocks `(a, b)` of the unit `1_{ab}` above a point. -/
def blockPair (l : Fin Q.k) : Fin Z.r × Fin Z.r := (Q.existsUnique_pairBlock l).exists.choose

/-! ### The duality of the points -/

/-- The points are injective. -/
theorem P_injective : Function.Injective Q.P := by
  intro l l' h
  by_contra hne
  have e := Q.mul l l'
  rw [ite_eq_right hne, h, Q.idem] at e
  exact Q.ne_zero l' e

/-- **The mate of a point is a point** (Lemma 15.17). The mate `E = D(P_l)` is an idempotent of `J`
with `E M ∈ ℂ E` for every `M ∈ J`, so it is the point under which it lies. -/
theorem exists_pairDual_eq (l : Fin Q.k) : ∃ m, pairDual (Q.P l) = Q.P m := by
  set E := pairDual (Q.P l) with hEdef
  have hE : E ∈ S.comparison := comparison_pairDual (Q.mem l)
  have Eidem : E * E = E := by rw [hEdef, ← pairDual_mul, Q.idem l]
  have Ene : E ≠ 0 := by
    intro h
    apply Q.ne_zero l
    rw [← pairDual_pairDual (Q.P l), ← hEdef, h, pairDual_zero]
  obtain ⟨c, hc⟩ := Q.span E hE
  have EP (m : Fin Q.k) : E * Q.P m = c m • Q.P m := by
    rw [hc, Finset.sum_mul, Finset.sum_eq_single m]
    · rw [Matrix.smul_mul, Q.idem]
    · intro n _ hn
      rw [Matrix.smul_mul, Q.mul, ite_eq_right hn, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ m) h
  obtain ⟨m, hm⟩ : ∃ m, c m ≠ 0 := by
    by_contra h
    push Not at h
    apply Ene
    rw [hc]
    exact Finset.sum_eq_zero fun n _ => by rw [h n, zero_smul]
  obtain ⟨μ, hμ⟩ := Q.character (comparison_pairDual (Q.mem m)) l
  have hEm : E * Q.P m = μ • E := by
    calc E * Q.P m = pairDual (pairDual (Q.P m) * Q.P l) := by
          rw [pairDual_mul, pairDual_pairDual]
      _ = μ • E := by rw [hμ, pairDual_smul]
  have key : c m • Q.P m = μ • E := by rw [← EP m, hEm]
  have μ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at key
    rcases smul_eq_zero.mp key with h | h
    · exact hm h
    · exact Q.ne_zero m h
  set t := μ⁻¹ * c m with ht
  have Et : E = t • Q.P m := by
    rw [ht, ← smul_smul, key, smul_smul, inv_mul_cancel₀ μ0, one_smul]
  have t0 : t ≠ 0 := mul_ne_zero (inv_ne_zero μ0) hm
  have tt : (t * t - t) • Q.P m = 0 := by
    have e := Eidem
    rw [Et, Matrix.smul_mul, Matrix.mul_smul, Q.idem, smul_smul] at e
    rw [sub_smul, e, sub_self]
  have t1 : t = 1 := by
    rcases smul_eq_zero.mp tt with h | h
    · have h' : t * (t - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' t0
      · linear_combination h''
    · exact absurd h (Q.ne_zero m)
  exact ⟨m, by rw [Et, t1, one_smul]⟩

/-- **The duality of the points** (Lemma 15.17): `P_(dualPt l) = D(P_l)`. -/
def dualPt (l : Fin Q.k) : Fin Q.k := (Q.exists_pairDual_eq l).choose

/-- The dual point is the pair dual of the point. -/
theorem P_dualPt (l : Fin Q.k) : Q.P (Q.dualPt l) = pairDual (Q.P l) :=
  (Q.exists_pairDual_eq l).choose_spec.symm

/-- The dual point is an involution. -/
theorem dualPt_dualPt (l : Fin Q.k) : Q.dualPt (Q.dualPt l) = l :=
  Q.P_injective (by rw [Q.P_dualPt, Q.P_dualPt, pairDual_pairDual])

/-- The trace of each block unit is real. -/
theorem trace_p_real (a : Fin Z.r) : star (Z.p a).trace = (Z.p a).trace := by
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp (Z.trace_pos a)
  apply Complex.ext <;> simp [← him]

/-- **(Lemma 15.17).** `n Tr P_λ = Tr p_a Tr p_b` for the pair `(a, b)` of the point, `n = |H_a|`. -/
theorem trace_point (l : Fin Q.k) {a b : Fin Z.r} (hab : Z.pairBlock a b * Q.P l = Q.P l) :
    ((S.live a).card : ℂ) * (Q.P l).trace = (Z.p a).trace * (Z.p b).trace := by
  set F := S.live a
  set R := (Z.p a).trace * (Z.p b).trace with hR
  set P := Q.P l
  have Rreal : star R = R := by rw [hR, star_mul', trace_p_real, trace_p_real]
  have R0 : R ≠ 0 := trace_pairBlock_ne_zero a b
  have hPc : P ∈ S.component a b := by
    have := pairBlock_mul_mem_component a b (Q.mem l); rwa [hab] at this
  obtain ⟨c, hc⟩ := (mem_component_iff a b P).mp hPc
  have hcF : P = ∑ g ∈ F, c g • S.pairUnit a b g := by
    rw [hc]
    refine (Finset.sum_subset (Finset.subset_univ F) fun g _ hgF => ?_).symm
    have h0 : S.loop a g = ⊥ := by
      by_contra h
      exact hgF (mem_live.mpr h)
    rw [pairUnit_eq_zero_of_loop_eq_bot h0, smul_zero]
  have coeff (h : A.G) (hh : h ∈ F) : ((S.pairUnit a b h)ᴴ * P).trace = c h * R := by
    rw [hcF, Matrix.mul_sum, trace_sum, Finset.sum_eq_single h]
    · rw [Matrix.mul_smul, trace_smul, trace_pairUnit a b (mem_live.mp hh), ite_eq_left rfl,
        smul_eq_mul]
    · intro g hg hgh
      rw [Matrix.mul_smul, trace_smul, trace_pairUnit a b (mem_live.mp hh),
        ite_eq_right (Ne.symm hgh), smul_zero]
    · intro hh'; exact absurd hh hh'
  have charval (h : A.G) (hh : h ∈ F) :
      ∃ μ : ℂ, star μ * μ = 1 ∧ c h * R = star μ * star P.trace := by
    have hg := mem_live.mp hh
    obtain ⟨μ, hμ⟩ := Q.character (pairUnit_mem a b h) l
    have hPh : P = Pᴴ := (Q.herm l).symm
    have hstar : (S.pairUnit a b h)ᴴ * P = star μ • P := by
      have := congrArg conjTranspose hμ
      rw [conjTranspose_mul, conjTranspose_smul, ← hPh] at this
      rw [← this]
      exact comparison_comm (StarMemClass.star_mem (pairUnit_mem a b h) :
        star (S.pairUnit a b h) ∈ S.comparison) (Q.mem l)
    refine ⟨μ, ?_, ?_⟩
    · have e : (S.pairUnit a b h)ᴴ * (S.pairUnit a b h * P) = P := by
        rw [← mul_assoc, (pairUnit_gram hg).1, hab]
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
  have hreal : star P.trace = P.trace := by rw [← trace_conjTranspose, Q.herm l]
  have trPP : P.trace = ∑ g ∈ F, star (c g) * c g * R := by
    have e1 : P.trace = (Pᴴ * P).trace := by rw [Q.herm l, Q.idem l]
    rw [e1]
    conv_lhs => rw [hcF]
    rw [conjTranspose_sum, Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, ← hcF, coeff g hg, smul_eq_mul, mul_assoc]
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
  have := mul_left_cancel₀ Pt0
    (by rw [total]; ring : P.trace * R = P.trace * ((F.card : ℂ) * P.trace))
  rw [this]

/-- All points of J have one trace. -/
theorem trace_eq (hfac : A.Factor) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ l, (Q.P l).trace = ρ := by
  by_cases h : Nonempty (Fin Z.r)
  · obtain ⟨a₀⟩ := h
    let n := (S.live a₀).card
    have npos : 0 < n := Finset.card_pos.mpr ⟨0, S.zero_mem_live a₀⟩
    obtain ⟨hre, him⟩ := Complex.pos_iff.mp (Z.trace_pos a₀)
    set r := (Z.p a₀).trace.re
    have hr : (Z.p a₀).trace = r := Complex.ext rfl (by simp [r, ← him])
    refine ⟨r * r / n, div_pos (mul_pos hre hre) (by exact_mod_cast npos), fun l => ?_⟩
    obtain ⟨a, b, hab⟩ := Q.exists_pairBlock l
    have t := Q.trace_point l hab
    rw [S.live_eq a a₀, Z.trace_eq hfac a a₀, Z.trace_eq hfac b a₀, hr] at t
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast npos.ne'
    push_cast
    rw [eq_div_iff hn, mul_comm]
    exact t
  · have empty : IsEmpty A.ι := by
      refine ⟨fun i => ?_⟩
      have e := congrFun (congrFun Z.sum i) i
      have : IsEmpty (Fin Z.r) := not_nonempty_iff.mp h
      simp at e
    refine ⟨1, one_pos, fun l => absurd ?_ (Q.ne_zero l)⟩
    ext ⟨i, _⟩
    exact isEmptyElim i

/-- **(Lemma 15.17).** J is the COPY code on its points. -/
theorem copyCode (hfac : A.Factor) :
    ∃ (ρ : ℝ) (c : ℂ), 0 < ρ ∧ c = ((Real.sqrt ρ)⁻¹ : ℝ) ∧ (∀ l, (Q.P l).trace = ρ) ∧
      (∀ l l', ((c • Q.P l)ᴴ * (c • Q.P l')).trace = if l = l' then 1 else 0) ∧
      (∀ l l', c⁻¹ • ((c • Q.P l) * (c • Q.P l')) = if l = l' then c • Q.P l else 0) ∧
      (∑ l, c • Q.P l = c • (1 : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ)) ∧
      (∀ M, M ∈ S.comparison ↔ M ∈ Submodule.span ℂ (Set.range fun l => c • Q.P l)) := by
  obtain ⟨ρ, ρpos, hρ⟩ := Q.trace_eq hfac
  obtain ⟨h1, h2, h3⟩ := copyCode_of_projections Q.P Q.herm Q.mul Q.sum ρpos hρ
  set c : ℂ := (((Real.sqrt ρ)⁻¹ : ℝ) : ℂ) with hc
  have c0 : c ≠ 0 := by
    rw [hc]
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr ρpos).ne'
  refine ⟨ρ, c, ρpos, rfl, hρ, h1, h2, h3, fun M => ⟨fun hM => ?_, fun hM => ?_⟩⟩
  · obtain ⟨t, rfl⟩ := Q.span M hM
    refine Submodule.sum_mem _ fun l _ => ?_
    have : t l • Q.P l = (t l * c⁻¹) • (c • Q.P l) := by
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ c0, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨l, rfl⟩ := hM
      exact S.comparison.smul_mem (Q.mem l) c
    | zero => exact S.comparison.zero_mem
    | add x y _ _ hx hy => exact S.comparison.add_mem hx hy
    | smul t x _ hx => exact S.comparison.smul_mem hx t

end Points

end LoopSystem

/-! ### The ungraded loops -/

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra)

end MatchingCutAlgebra

end SymPlGH.Evaluation.Odd.Selection

namespace SymPlGH.Evaluation.Odd.Selection.LoopSystem

attribute [local simp] Function.swap
open Matrix
open scoped BigOperators Kronecker ComplexOrder
variable {A : MatchingCutAlgebra} {Z : CentralBlocks A} (S : LoopSystem Z)
variable {S}
variable (S)
variable {S}
variable (S)
variable {S}
variable (S)
variable {S}
variable (S)
variable {S}
variable (S)
variable {S}

/-- The mate of `1_{ab}` is `1_{ba}`. -/
theorem pairDual_pairBlock (a b : Fin Z.r) : pairDual (Z.pairBlock a b) = Z.pairBlock b a :=
  pairDual_kron _ _

end SymPlGH.Evaluation.Odd.Selection.LoopSystem

namespace SymPlGH.Evaluation.Odd.Selection.LoopSystem.Points

attribute [local simp] Function.swap
open Matrix
open scoped BigOperators Kronecker ComplexOrder
variable {A : MatchingCutAlgebra} {Z : CentralBlocks A} (S : LoopSystem Z)
variable {S}
variable (S)
variable {S}
variable (S)
variable {S}
variable (S)
variable {S}
variable (S)
variable {S}
variable (S)
variable {S}
variable (S)
variable {S}
variable (Q : S.Points)

/-- Each point lies under the pair block of its block pair. -/
theorem pairBlock_blockPair (l : Fin Q.k) :
    Z.pairBlock (Q.blockPair l).1 (Q.blockPair l).2 * Q.P l = Q.P l :=
  (Q.existsUnique_pairBlock l).exists.choose_spec

/-- The block pair of a point is `(a, b)` exactly when the point lies under the pair block of `(a,
    b)`. -/
theorem blockPair_eq_iff {l : Fin Q.k} {a b : Fin Z.r} :
    Q.blockPair l = (a, b) ↔ Z.pairBlock a b * Q.P l = Q.P l := by
  constructor
  · intro h
    have := Q.pairBlock_blockPair l
    rw [h] at this
    exact this
  · intro h
    exact (Q.existsUnique_pairBlock l).unique (Q.pairBlock_blockPair l) h

/-- **(Lemma 15.17).** The points under `1_{ab}` sum to `1_{ab}`. -/
theorem sum_points_under (a b : Fin Z.r) :
    ∑ l ∈ Finset.univ.filter (fun l => Q.blockPair l = (a, b)), Q.P l = Z.pairBlock a b := by
  rw [Finset.sum_filter]
  calc ∑ l, (if Q.blockPair l = (a, b) then Q.P l else 0) = ∑ l, Z.pairBlock a b * Q.P l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs with h
        · exact (Q.blockPair_eq_iff.mp h).symm
        · rcases Q.pairBlock_mul_point a b l with h' | h'
          · exact h'.symm
          · exact absurd (Q.blockPair_eq_iff.mpr h') h
    _ = Z.pairBlock a b := by rw [← Finset.mul_sum, Q.sum, Matrix.mul_one]

/-- The dual of a point under `1_{ab}` lies under `1_{ba}`. -/
theorem blockPair_dualPt (l : Fin Q.k) : Q.blockPair (Q.dualPt l) = (Q.blockPair l).swap := by
  have h := Q.pairBlock_blockPair l
  show Q.blockPair (Q.dualPt l) = ((Q.blockPair l).2, (Q.blockPair l).1)
  apply Q.blockPair_eq_iff.mpr
  rw [Q.P_dualPt, ← pairDual_pairBlock, ← pairDual_mul,
    comparison_comm (Q.mem l) (pairBlock_mem _ _), h]

end SymPlGH.Evaluation.Odd.Selection.LoopSystem.Points
