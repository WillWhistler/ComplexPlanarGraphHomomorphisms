module

public import SymPlGH.Paper.RealHadamard.PaleyMatrix
public import SymPlGH.Paper.Example.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.SeparationQuotient.Section
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

@[expose] public section

attribute [local simp] Function.swap

/-!
# The rank of a sum of tensor powers

Let `M` be a complex matrix with rows `r_i` (indexed by a finite type `R`, columns by a finite
type `C`). For `n ≥ 1` the sum `∑_i r_i^{⊗n}` is read as the matrix `T_n` with rows indexed by
`C` (the first tensor factor) and columns by `Fin (n - 1) → C` (the remaining factors):

  `T_n(j; f) = ∑_i r_i(j) ∏_k r_i(f k)`.

Write the rows as `r_i = c_i w_{κ(i)}` with `w_κ` nonzero and pairwise not proportional, and put
`s_κ(n) = ∑_{κ(i) = κ} c_i^n`. This file proves:

* the rank formula: for `n` at least the number of the `w_κ`, the rank of `T_n` is the dimension
  of the span of the `w_κ` with `s_κ(n) ≠ 0` (`rank_tensorPowerSum`); the tensor powers
  `w_κ^{⊗(n-1)}` are linearly independent (`linearIndependent_tensorPowerRows`);
* for infinitely many even `n` the rank of `T_n` is the rank of `M`
  (`infinite_even_rank_tensorPowerSum_eq`); the proof finds infinitely many even `n` at which
  every nonzero `c_i^n` has positive real part, by compactness of the torus;
* if `M G Mᵀ = F` then `rank F ≤ rank M`, hence `rank F ≤ rank T_n` for those `n`
  (`infinite_even_rank_le_tensorPowerSum`);
* if moreover `F` has nonzero rows with entries in `{0, 1, -1}`, then for every even `n` at least
  the number of rows, `rank T_n = rank M ≥ rank F` (`rank_tensorPowerSum_eq_of_signRows`); the
  bipartite double of the twinned Paley matrix of order twelve (order 48) has rank 24 and such
  rows, so `rank T_n ≥ 24` for every even `n ≥ 48` (`twentyFour_le_rank_tensorPowerSum`);
* "infinitely many" cannot be replaced by "every": rows `e₀₀ + e₀₁`, `e₀₀ - e₀₁`, `e₁₁`, `-e₁₁`
  give rank 3, while `T_n` has rank at most 2 at every odd `n` (`counterexample_rank`,
  `counterexample_rank_tensorPowerSum_le`).
-/

noncomputable section

open scoped BigOperators
open Matrix Module Submodule

namespace SymPlGH.Paper.TensorPowerRank

section Defs

variable {R C : Type} [Fintype R] [Fintype C]

/-- The sum of the `n`-th tensor powers of the rows of `M`, read as a matrix with the first
tensor factor as row index and the other `n - 1` factors as column index. -/
def tensorPowerSum (M : Matrix R C ℂ) (n : ℕ) : Matrix C (Fin (n - 1) → C) ℂ :=
  Matrix.of fun j f => ∑ i, M i j * ∏ k, M i (f k)

/-- The matrix whose rows are the `p`-th tensor powers of the vectors `w κ`. -/
def tensorPowerRows {ι : Type} (w : ι → C → ℂ) (p : ℕ) : Matrix ι (Fin p → C) ℂ :=
  Matrix.of fun κ f => ∏ k, w κ (f k)

/-- The power sum `s_κ(n) = ∑_{κ(i) = κ} c_i^n` of the coefficients in the class `κ`. -/
def powerSum {ι : Type} [DecidableEq ι] (c : R → ℂ) (κ : R → ι) (n : ℕ) (k : ι) : ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i => κ i = k), c i ^ n

omit [Fintype C] in
theorem tensorPowerSum_eq_mul (M : Matrix R C ℂ) (n : ℕ) :
    tensorPowerSum M n = Mᵀ * tensorPowerRows M (n - 1) := by
  ext j f
  simp [tensorPowerSum, tensorPowerRows, Matrix.mul_apply]

/-- The rank of a sum of tensor powers is at most the rank of the matrix of the rows. -/
theorem rank_tensorPowerSum_le (M : Matrix R C ℂ) (n : ℕ) :
    (tensorPowerSum M n).rank ≤ M.rank := by
  rw [tensorPowerSum_eq_mul]
  exact (rank_mul_le_left _ _).trans (rank_transpose M).le

end Defs

section Independence

variable {C : Type} [Fintype C]

/-- If `w` is not a multiple of the nonzero vector `v`, some vector is orthogonal to `v` and not
to `w`. -/
theorem exists_dotProduct_eq_zero_ne_zero {v w : C → ℂ} (hv : v ≠ 0)
    (hw : ∀ a : ℂ, w ≠ a • v) : ∃ u : C → ℂ, u ⬝ᵥ v = 0 ∧ u ⬝ᵥ w ≠ 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  by_contra h
  push Not at h
  apply hw (w j₀ / v j₀)
  ext j
  have h' := h (v j₀ • Pi.single j 1 - v j • Pi.single j₀ 1) (by
    simp only [sub_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    ring)
  simp only [sub_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul] at h'
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj₀ ⊢
  field_simp
  linear_combination h'

/-- Some map from `Fin p` to `ι` reaches every element other than `κ₀`, once `ι` has at most
`p + 1` elements. -/
theorem exists_cover {ι : Type} [Fintype ι] [DecidableEq ι] (κ₀ : ι) {p : ℕ}
    (hp : Fintype.card ι ≤ p + 1) : ∃ h : Fin p → ι, ∀ κ, κ ≠ κ₀ → ∃ k, h k = κ := by
  let S := Finset.univ.erase κ₀
  have hS : S.card ≤ p := by
    have := Finset.card_erase_of_mem (Finset.mem_univ κ₀)
    rw [Finset.card_univ] at this
    simp only [S]
    omega
  refine ⟨fun k => if hk : k.val < S.card then (S.equivFin.symm ⟨k.val, hk⟩ : ι) else κ₀, ?_⟩
  intro κ hκ
  have hmem : κ ∈ S := Finset.mem_erase.mpr ⟨hκ, Finset.mem_univ κ⟩
  let i := S.equivFin ⟨κ, hmem⟩
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hS⟩, ?_⟩
  simp only [i.isLt, dite_true]
  simp [i]

/-- Contracting a tensor power `w^{⊗p}` with `u_1 ⊗ ⋯ ⊗ u_p` gives `∏_k (u_k · w)`. -/
theorem sum_prod_mul_prod {p : ℕ} (u : Fin p → C → ℂ) (w : C → ℂ) :
    ∑ f : Fin p → C, (∏ k, u k (f k)) * ∏ k, w (f k) = ∏ k, u k ⬝ᵥ w := by
  simp only [dotProduct]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]

/-- **Tensor powers of pairwise non-proportional vectors are independent.** If the vectors `w κ`
are nonzero and pairwise not proportional, and there are at most `p + 1` of them, their
`p`-th tensor powers are linearly independent. -/
theorem linearIndependent_tensorPowerRows {ι : Type} [Fintype ι] (w : ι → C → ℂ)
    (hw₀ : ∀ κ, w κ ≠ 0) (hw : ∀ κ κ', κ ≠ κ' → ∀ a : ℂ, w κ ≠ a • w κ') {p : ℕ}
    (hp : Fintype.card ι ≤ p + 1) : LinearIndependent ℂ (tensorPowerRows w p).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg κ₀
  obtain ⟨h, hh⟩ := exists_cover κ₀ hp
  have hu : ∀ κ, ∃ u : C → ℂ, (κ ≠ κ₀ → u ⬝ᵥ w κ = 0) ∧ u ⬝ᵥ w κ₀ ≠ 0 := by
    intro κ
    by_cases hk : κ = κ₀
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp (hw₀ κ₀)
      exact ⟨Pi.single j 1, fun h' => (h' hk).elim, by simpa [single_dotProduct] using hj⟩
    · obtain ⟨u, hu₁, hu₂⟩ := exists_dotProduct_eq_zero_ne_zero (hw₀ κ) (hw κ₀ κ (Ne.symm hk))
      exact ⟨u, fun _ => hu₁, hu₂⟩
  choose u hu₁ hu₂ using hu
  let U : Fin p → C → ℂ := fun k => u (h k)
  have key : ∑ f : Fin p → C, (∏ k, U k (f k)) * (∑ κ, g κ • (tensorPowerRows w p).row κ) f =
      ∑ κ, g κ * ∏ k, U k ⬝ᵥ w κ := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [← sum_prod_mul_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [tensorPowerRows, Matrix.row, Matrix.of_apply]
    ring
  rw [hg] at key
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at key
  rw [Finset.sum_eq_single κ₀] at key
  · have hprod : ∏ k, U k ⬝ᵥ w κ₀ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => hu₂ (h k)
    exact (mul_eq_zero.mp key.symm).resolve_right hprod
  · intro κ _ hκ
    obtain ⟨k, hk⟩ := hh κ hκ
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
    simp only [U, hk]
    exact hu₁ κ hκ
  · intro h'
    exact (h' (Finset.mem_univ _)).elim

end Independence

section RankFormula

variable {R C ι : Type} [Fintype R] [Fintype C] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Multiplying on the right by a matrix with linearly independent rows keeps the rank. -/
theorem rank_mul_of_linearIndependent {X Y : Type} [Fintype Y] (A : Matrix X ι ℂ)
    (B : Matrix ι Y ℂ) (hB : LinearIndependent ℂ B.row) : (A * B).rank = A.rank := by
  have hr : ∀ {p q : Type} [Fintype q] (M : Matrix p q ℂ),
      finrank ℂ (LinearMap.range M.mulVecLin) = M.rank := fun M => by
    rw [Matrix.range_mulVecLin, ← Matrix.cRank_toNat_eq_finrank, Matrix.cRank_toNat_eq_rank]
  have hsurj : LinearMap.range B.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hr B, hB.rank_matrix, Module.finrank_fintype_fun_eq_card]
  rw [← hr, ← hr A, Matrix.mulVecLin_mul, LinearMap.range_comp, hsurj, Submodule.map_top]

omit [Fintype C] [Fintype ι] [DecidableEq ι] in
/-- The span of the vectors `s κ • w κ` is the span of the `w κ` with `s κ ≠ 0`. -/
theorem span_range_smul (s : ι → ℂ) (w : ι → C → ℂ) :
    span ℂ (Set.range fun k => s k • w k) = span ℂ (w '' {k | s k ≠ 0}) := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : s k = 0
    · simp [hk]
    · exact smul_mem _ _ (subset_span ⟨k, hk, rfl⟩)
  · rw [span_le]
    rintro _ ⟨k, hk, rfl⟩
    have e : w k = (s k)⁻¹ • (s k • w k) := by rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
    rw [SetLike.mem_coe, e]
    exact smul_mem _ _ (subset_span ⟨k, rfl⟩)

omit [Fintype C] in
theorem tensorPowerSum_eq_of_decomposition {M : Matrix R C ℂ} {w : ι → C → ℂ} {c : R → ℂ}
    {κ : R → ι} (hM : ∀ i, M i = c i • w (κ i)) {n : ℕ} (hn : 0 < n) :
    tensorPowerSum M n =
      (Matrix.of fun j k => powerSum c κ n k * w k j) * tensorPowerRows w (n - 1) := by
  ext j f
  have hMij : ∀ i l, M i l = c i * w (κ i) l := fun i l => by rw [hM i]; rfl
  simp only [tensorPowerSum, tensorPowerRows, powerSum, Matrix.mul_apply, Matrix.of_apply,
    Finset.sum_mul, hMij]
  rw [← Finset.sum_fiberwise Finset.univ κ]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i hi => ?_
  have hik : κ i = k := (Finset.mem_filter.mp hi).2
  rw [hik, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have : c i ^ n = c i * c i ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [this]
  ring

/-- **The rank formula.** Let the rows of `M` be `c_i • w_{κ(i)}` with the `w_κ` nonzero and
pairwise not proportional. For `n ≥ 1` at least the number of the `w_κ`, the rank of the sum
of the `n`-th tensor powers of the rows is the dimension of the span of the `w_κ` whose power
sum `s_κ(n) = ∑_{κ(i) = κ} c_i^n` is nonzero. -/
theorem rank_tensorPowerSum {M : Matrix R C ℂ} {w : ι → C → ℂ} {c : R → ℂ} {κ : R → ι}
    (hw₀ : ∀ k, w k ≠ 0) (hw : ∀ k k', k ≠ k' → ∀ a : ℂ, w k ≠ a • w k')
    (hM : ∀ i, M i = c i • w (κ i)) {n : ℕ} (hn : 0 < n) (hm : Fintype.card ι ≤ n) :
    (tensorPowerSum M n).rank = finrank ℂ (span ℂ (w '' {k | powerSum c κ n k ≠ 0})) := by
  rw [tensorPowerSum_eq_of_decomposition hM hn,
    rank_mul_of_linearIndependent _ _
      (linearIndependent_tensorPowerRows w hw₀ hw (by omega)),
    ← Matrix.cRank_toNat_eq_rank, Matrix.cRank_toNat_eq_finrank, ← span_range_smul]
  congr 3

end RankFormula

section Decomposition

variable {R C : Type} [Fintype R] [Fintype C]

/-- Every matrix with a nonzero row has its rows written as multiples `c_i • M_{κ(i)}` of a set
`S` of its nonzero rows, pairwise not proportional, each representing itself. -/
theorem exists_rowDecomposition (M : Matrix R C ℂ) (hM : ∃ i, M i ≠ 0) :
    ∃ (S : Finset R) (c : R → ℂ) (κ : R → S),
      (∀ k : S, M k ≠ 0) ∧ (∀ k k' : S, k ≠ k' → ∀ a : ℂ, M k ≠ a • M k') ∧
      (∀ i, M i = c i • M (κ i)) ∧ (∀ k : S, κ k = k ∧ c k = 1) := by
  classical
  let P : R → R → Prop := fun i j => M j ≠ 0 ∧ ∃ a : ℂ, M i = a • M j
  have hrefl : ∀ i, M i ≠ 0 → P i i := fun i h => ⟨h, 1, by simp⟩
  have htrans : ∀ i j, M i ≠ 0 → P i j → ∀ k, P j k ↔ P i k := by
    rintro i j hi ⟨hj, a, ha⟩ k
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hi (by simpa using ha)
    constructor
    · rintro ⟨hk, b, hb⟩
      exact ⟨hk, a * b, by rw [ha, hb, smul_smul]⟩
    · rintro ⟨hk, b, hb⟩
      refine ⟨hk, a⁻¹ * b, ?_⟩
      rw [← smul_smul, ← hb, ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  let rep : R → R := fun i => if h : M i ≠ 0 then (⟨i, hrefl i h⟩ : ∃ j, P i j).choose else i
  have hrep_spec : ∀ i, M i ≠ 0 → P i (rep i) := by
    intro i h
    simp only [rep, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact (⟨i, hrefl i h⟩ : ∃ j, P i j).choose_spec
  have hchoose : ∀ (p p' : R → Prop) (h : ∃ x, p x) (h' : ∃ x, p' x), p = p' →
      h.choose = h'.choose := by
    intro p p' h h' e
    subst e
    rfl
  have hrep_eq : ∀ i j, M i ≠ 0 → P i j → rep j = rep i := by
    intro i j hi hij
    have hj : M j ≠ 0 := by
      rcases hij with ⟨hj, -⟩
      exact hj
    simp only [rep, ne_eq, hi, hj, not_false_eq_true, ↓reduceDIte]
    refine hchoose _ _ _ _ ?_
    funext k
    exact propext (htrans i j hi hij k)
  have hrep_rep : ∀ i, M i ≠ 0 → rep (rep i) = rep i := fun i hi =>
    hrep_eq i (rep i) hi (hrep_spec i hi)
  let S : Finset R := Finset.univ.filter fun j => M j ≠ 0 ∧ rep j = j
  have hmemS : ∀ i, M i ≠ 0 → rep i ∈ S := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrep_spec i hi).1, hrep_rep i hi⟩
  obtain ⟨i₀, hi₀⟩ := hM
  let s₀ : S := ⟨rep i₀, hmemS i₀ hi₀⟩
  let κ : R → S := fun i => if h : M i ≠ 0 then ⟨rep i, hmemS i h⟩ else s₀
  let c : R → ℂ := fun i => if h : M i ≠ 0 then (hrep_spec i h).2.choose else 0
  have hdec : ∀ i, M i = c i • M (κ i) := by
    intro i
    by_cases h : M i ≠ 0
    · simp only [c, κ, ne_eq, h, not_false_eq_true, ↓reduceDIte]
      exact (hrep_spec i h).2.choose_spec
    · push Not at h
      simp only [c, κ, h, ne_eq, not_true_eq_false, ↓reduceDIte, zero_smul]
  have hSprop : ∀ k : S, M k ≠ 0 ∧ rep k = k := fun k => (Finset.mem_filter.mp k.2).2
  have hκS : ∀ k : S, κ k = k := by
    intro k
    apply Subtype.ext
    simp only [κ, ne_eq, (hSprop k).1, not_false_eq_true, ↓reduceDIte]
    exact (hSprop k).2
  refine ⟨S, c, κ, fun k => (hSprop k).1, ?_, hdec, fun k => ⟨hκS k, ?_⟩⟩
  · intro k k' hkk' a ha
    apply hkk'
    have h1 := hrep_eq k k' (hSprop k).1 ⟨(hSprop k').1, a, ha⟩
    apply Subtype.ext
    rw [← (hSprop k).2, ← (hSprop k').2, h1]
  · have h1 := hdec k
    rw [hκS k] at h1
    have h2 : (c k - 1) • M k = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
    have h3 := (smul_eq_zero.mp h2).resolve_right (hSprop k).1
    exact sub_eq_zero.mp h3

omit [Fintype R] [Fintype C] in
/-- Under such a decomposition, the representatives span the rows of `M`. -/
theorem span_range_eq_of_decomposition {M : Matrix R C ℂ} {S : Finset R} {c : R → ℂ}
    {κ : R → S} (hdec : ∀ i, M i = c i • M (κ i)) :
    span ℂ (Set.range fun k : S => M k) = span ℂ (Set.range M.row) := by
  apply le_antisymm
  · exact span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩)
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    show M i ∈ _
    rw [hdec i]
    exact smul_mem _ _ (subset_span ⟨κ i, rfl⟩)

/-- If, for a decomposition of the rows of `M` as above, no power sum vanishes at `n ≥ 1` and `n`
is at least the number of rows, then the sum of `n`-th tensor powers has the rank of `M`. -/
theorem rank_tensorPowerSum_eq_of_powerSum_ne_zero [DecidableEq R] {M : Matrix R C ℂ} {S : Finset R}
    {c : R → ℂ} {κ : R → S} (h₀ : ∀ k : S, M k ≠ 0)
    (hp : ∀ k k' : S, k ≠ k' → ∀ a : ℂ, M k ≠ a • M k') (hdec : ∀ i, M i = c i • M (κ i))
    {n : ℕ} (hn : 0 < n) (hq : Fintype.card R ≤ n)
    (hs : ∀ k : S, powerSum c κ n k ≠ 0) : (tensorPowerSum M n).rank = M.rank := by
  have hcard : Fintype.card S ≤ n := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ S).trans hq
  have hset : {k : S | powerSum c κ n k ≠ 0} = Set.univ := Set.eq_univ_of_forall hs
  rw [rank_tensorPowerSum (w := fun k : S => M k) h₀ hp hdec hn hcard, hset, Set.image_univ,
    span_range_eq_of_decomposition hdec, ← Matrix.col_transpose, ← Matrix.cRank_toNat_eq_finrank,
    Matrix.cRank_toNat_eq_rank, Matrix.rank_transpose]

end Decomposition

section Torus

variable {R : Type} [Fintype R]

theorem strictMono_add_le {φ : ℕ → ℕ} (hφ : StrictMono φ) (a b : ℕ) :
    φ a + b ≤ φ (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have := hφ (show a + b < a + b + 1 by omega)
    rw [show a + (b + 1) = a + b + 1 by omega]
    omega

/-- **Pigeonhole on the torus.** For finitely many complex numbers `c_i` there are infinitely
many even `n ≥ 1` at which every nonzero `c_i^n` has positive real part. -/
theorem infinite_even_re_pow_pos (c : R → ℂ) :
    Set.Infinite {n : ℕ | Even n ∧ 0 < n ∧ ∀ i, c i ≠ 0 → 0 < (c i ^ n).re} := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro N₀
  let u : R → ℂ := fun i => if c i = 0 then 1 else c i / (‖c i‖ : ℂ)
  have hu : ∀ i, ‖u i‖ = 1 := by
    intro i
    by_cases h : c i = 0
    · simp [u, h]
    · simp only [u, h, ite_false, norm_div, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.mpr h)
  let x : ℕ → R → ℂ := fun m i => u i ^ (2 * m)
  have hx : ∀ m, x m ∈ Metric.closedBall (0 : R → ℂ) 1 := by
    intro m
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp [x, norm_pow, hu]
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : R → ℂ) 1).tendsto_subseq hx
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq 1 one_pos
  let m := K + (N₀ + 1)
  have hφm : φ K + (N₀ + 1) ≤ φ m := strictMono_add_le hφ K (N₀ + 1)
  have hd := hK m (by omega)
  let d := φ m - φ K
  refine ⟨2 * d, ⟨even_two_mul d, by omega, ?_⟩, by omega⟩
  intro i hci
  have hi : dist (x (φ m) i) (x (φ K) i) < 1 :=
    lt_of_le_of_lt (dist_le_pi_dist _ _ i) hd
  have hnorm : ‖u i ^ (2 * d) - 1‖ < 1 := by
    have e : u i ^ (2 * φ m) = u i ^ (2 * φ K) * u i ^ (2 * d) := by
      rw [← pow_add]
      congr 1
      omega
    rw [dist_eq_norm] at hi
    simp only [x] at hi
    rw [e, show u i ^ (2 * φ K) * u i ^ (2 * d) - u i ^ (2 * φ K) =
      u i ^ (2 * φ K) * (u i ^ (2 * d) - 1) by ring, norm_mul, norm_pow, hu, one_pow,
      one_mul] at hi
    exact hi
  have hre : 0 < (u i ^ (2 * d)).re := by
    have h1 := Complex.abs_re_le_norm (u i ^ (2 * d) - 1)
    have h2 : (u i ^ (2 * d) - 1).re = (u i ^ (2 * d)).re - 1 := by simp
    rw [h2] at h1
    have := (abs_le.mp h1).1
    linarith
  have hcu : c i = (‖c i‖ : ℂ) * u i := by
    have hn : (‖c i‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hci)
    simp only [u, hci, ite_false]
    field_simp
  rw [hcu, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_pos (pow_pos (norm_pos_iff.mpr hci) _) hre

end Torus

section InfinitelyMany

variable {R C : Type} [Fintype R] [Fintype C]

omit [Fintype C] in
theorem tensorPowerSum_zero (n : ℕ) : tensorPowerSum (0 : Matrix R C ℂ) n = 0 := by
  ext j f
  simp [tensorPowerSum]

theorem infinite_even : Set.Infinite {n : ℕ | Even n} :=
  Set.infinite_of_forall_exists_gt fun a => ⟨2 * (a + 1), even_two_mul _, by omega⟩

/-- **Infinitely many arities.** For infinitely many even `n`, the sum of the `n`-th tensor powers
of the rows of `M` has the rank of `M`. -/
theorem infinite_even_rank_tensorPowerSum_eq (M : Matrix R C ℂ) :
    Set.Infinite {n : ℕ | Even n ∧ (tensorPowerSum M n).rank = M.rank} := by
  classical
  by_cases hM : ∃ i, M i ≠ 0
  · obtain ⟨S, c, κ, h₀, hp, hdec, hrep⟩ := exists_rowDecomposition M hM
    refine ((infinite_even_re_pow_pos c).sdiff (Set.finite_lt_nat (Fintype.card R))).mono ?_
    rintro n ⟨⟨hev, hn, hpos⟩, hq⟩
    simp only [Set.mem_ofPred_eq, not_lt] at hq
    refine ⟨hev, rank_tensorPowerSum_eq_of_powerSum_ne_zero h₀ hp hdec hn hq fun k => ?_⟩
    have hre : 0 < (powerSum c κ n k).re := by
      simp only [powerSum, Complex.re_sum]
      refine Finset.sum_pos' (fun i _ => ?_) ⟨k, ?_, ?_⟩
      · by_cases hci : c i = 0
        · simp [hci, zero_pow hn.ne']
        · exact (hpos i hci).le
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrep k).1⟩
      · simp [(hrep k).2]
    intro h
    rw [h] at hre
    simp at hre
  · push Not at hM
    have h0 : M = 0 := funext hM
    subst h0
    refine infinite_even.mono fun n hn => ⟨hn, ?_⟩
    rw [tensorPowerSum_zero]
    simp

/-- For infinitely many `n`, the sum of the `n`-th tensor powers of the rows of `M` has the rank
of `M`. -/
theorem infinite_rank_tensorPowerSum_eq (M : Matrix R C ℂ) :
    Set.Infinite {n : ℕ | (tensorPowerSum M n).rank = M.rank} :=
  (infinite_even_rank_tensorPowerSum_eq M).mono fun _ h => (by exact h.2)

/-- If `M G Mᵀ = F`, the rank of `F` is at most the rank of `M`. -/
theorem rank_le_of_mul_mul_transpose_eq {M : Matrix R C ℂ} {G : Matrix C C ℂ}
    {F : Matrix R R ℂ} (h : M * G * Mᵀ = F) : F.rank ≤ M.rank := by
  rw [← h]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)

/-- **Through `F`.** If `M G Mᵀ = F`, then for infinitely many even `n` the sum of the `n`-th
tensor powers of the rows of `M` has rank at least the rank of `F`. -/
theorem infinite_even_rank_le_tensorPowerSum {M : Matrix R C ℂ} {G : Matrix C C ℂ}
    {F : Matrix R R ℂ} (h : M * G * Mᵀ = F) :
    Set.Infinite {n : ℕ | Even n ∧ F.rank ≤ (tensorPowerSum M n).rank} :=
  (infinite_even_rank_tensorPowerSum_eq M).mono <| by
    rintro n ⟨he, hr⟩
    exact ⟨he, hr ▸ rank_le_of_mul_mul_transpose_eq h⟩

end InfinitelyMany

section SignRows

variable {R C : Type} [Fintype R] [Fintype C]

omit [Fintype R] in
theorem mul_mul_transpose_row {M : Matrix R C ℂ} {G : Matrix C C ℂ} {i k : R} {a : ℂ}
    (h : M i = a • M k) (j : R) : (M * G * Mᵀ) i j = a * (M * G * Mᵀ) k j := by
  have hl : ∀ l, M i l = a * M k l := fun l => by rw [h]; rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, hl]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

omit [Fintype R] in
/-- Two rows of a matrix with entries in `{0, 1, -1}`, the second one nonzero, are proportional
only with factor `1` or `-1`. -/
theorem eq_one_or_neg_one_of_signRows {F : Matrix R R ℂ}
    (hent : ∀ i j, F i j = 0 ∨ F i j = 1 ∨ F i j = -1) {i k : R} {a : ℂ} (hk : F k ≠ 0)
    (ha : a ≠ 0) (h : ∀ j, F i j = a * F k j) : a = 1 ∨ a = -1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  have hkj : F k j = 1 ∨ F k j = -1 := (hent k j).resolve_left hj
  have hij := h j
  rcases hent i j with h0 | h1 | h1 <;> rcases hkj with e | e <;> rw [e] at hij
  · exact absurd (by simpa [h0] using hij.symm) ha
  · exact absurd (by simpa [h0] using hij.symm) ha
  all_goals rw [h1] at hij
  all_goals first
    | left; linear_combination hij
    | left; linear_combination -hij
    | right; linear_combination hij
    | right; linear_combination -hij

/-- **Rows with entries `0, ±1`.** Let `M G Mᵀ = F` where every row of `F` is nonzero and every
entry of `F` is `0`, `1` or `-1`. Then for every even `n` at least the number of rows, the sum
of the `n`-th tensor powers of the rows of `M` has the rank of `M`, which is at least the rank
of `F`. -/
theorem rank_tensorPowerSum_eq_of_signRows {M : Matrix R C ℂ} {G : Matrix C C ℂ}
    {F : Matrix R R ℂ} (hF : M * G * Mᵀ = F) (hrow : ∀ i, F i ≠ 0)
    (hent : ∀ i j, F i j = 0 ∨ F i j = 1 ∨ F i j = -1) {n : ℕ} (hn : Even n)
    (hq : Fintype.card R ≤ n) :
    (tensorPowerSum M n).rank = M.rank ∧ F.rank ≤ (tensorPowerSum M n).rank := by
  classical
  have heq : (tensorPowerSum M n).rank = M.rank := by
    by_cases hM : ∃ i, M i ≠ 0
    · obtain ⟨S, c, κ, h₀, hp, hdec, hrep⟩ := exists_rowDecomposition M hM
      have hn0 : 0 < n := by
        obtain ⟨i, -⟩ := hM
        have := Fintype.card_pos_iff.mpr ⟨i⟩
        omega
      refine rank_tensorPowerSum_eq_of_powerSum_ne_zero h₀ hp hdec hn0 hq fun k => ?_
      have hc : ∀ i, c i ^ n = 1 := by
        intro i
        have hMi : M i ≠ 0 := by
          intro h
          apply hrow i
          ext j
          rw [← hF]
          simp [Matrix.mul_apply, show ∀ l, M i l = 0 from fun l => congrFun h l]
        have hci : c i ≠ 0 := by
          intro h
          apply hMi
          rw [hdec i, h, zero_smul]
        have hrowk : F (κ i) ≠ 0 := hrow _
        have hpm := eq_one_or_neg_one_of_signRows hent hrowk hci fun j => by
          rw [← hF]
          exact mul_mul_transpose_row (hdec i) j
        rcases hpm with h | h <;> rw [h]
        · exact one_pow n
        · exact hn.neg_one_pow
      simp only [powerSum, hc, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrep k).1⟩⟩)
    · push Not at hM
      have h0 : M = 0 := funext hM
      subst h0
      rw [tensorPowerSum_zero]
      simp
  exact ⟨heq, heq ▸ rank_le_of_mul_mul_transpose_eq hF⟩

end SignRows

section TwinnedDouble

open SymPlGH.Paper.Example

variable {q : ℕ}

/-- The bipartite double `[[0, H], [Hᵀ, 0]]` of `H`, with rows and columns indexed by a shore
and an index of `H`, over `ℂ`. -/
def bipartiteDouble (H : Matrix (Fin q) (Fin q) ℤ) : Matrix (Bool × Fin q) (Bool × Fin q) ℂ :=
  Matrix.of fun x y =>
    if x.1 = y.1 then 0 else if x.1 = false then (H x.2 y.2 : ℂ) else (H y.2 x.2 : ℂ)

variable (q) in
/-- The twin signs: a colour `(s, a, u)` goes to `(-1)^u` times the basis vector `(s, a)`. -/
def twinSign : Matrix (Colour q) (Bool × Fin q) ℂ :=
  Matrix.of fun x z => if (x.1, x.2.1) = z then (-1) ^ x.2.2.toNat else 0

variable (q) in
/-- The choice of the colours with twin bit `false`. -/
def twinFalse : Matrix (Bool × Fin q) (Colour q) ℂ :=
  Matrix.of fun z x => if x = (z.1, z.2, false) then 1 else 0

theorem twinSign_mul {X : Type} [Fintype X] (A : Matrix (Bool × Fin q) X ℂ) (x : Colour q)
    (z : X) : (twinSign q * A) x z = (-1) ^ x.2.2.toNat * A (x.1, x.2.1) z := by
  simp [Matrix.mul_apply, twinSign, ite_mul, Finset.sum_ite_eq]

theorem mul_twinSign_transpose {X : Type} (A : Matrix X (Bool × Fin q) ℂ) (x : X)
    (y : Colour q) : (A * (twinSign q)ᵀ) x y = A x (y.1, y.2.1) * (-1) ^ y.2.2.toNat := by
  simp [Matrix.mul_apply, twinSign, mul_ite, Finset.sum_ite_eq]

theorem twinFalse_mul_twinSign : twinFalse q * twinSign q = 1 := by
  ext z z'
  simp only [Matrix.mul_apply, twinFalse, twinSign, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply]
  simp

theorem twinnedDouble_eq (H : Matrix (Fin q) (Fin q) ℤ) :
    (twinnedDouble H).map (Int.cast : ℤ → ℂ) =
      twinSign q * bipartiteDouble H * (twinSign q)ᵀ := by
  ext x y
  rw [mul_twinSign_transpose, twinSign_mul]
  simp only [Matrix.map_apply, twinnedDouble, bipartiteDouble, Matrix.of_apply]
  split_ifs <;> push_cast <;> ring

theorem bipartiteDouble_mul_transpose {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H) :
    bipartiteDouble H * (bipartiteDouble H)ᵀ = (q : ℂ) • (1 : Matrix (Bool × Fin q) _ ℂ) := by
  have hrow : ∀ a b, ∑ c, (H a c : ℂ) * H b c = if a = b then (q : ℂ) else 0 := by
    intro a b
    have := congrArg (Int.cast : ℤ → ℂ) (hH.sum_row a b)
    push_cast at this
    exact this
  have hcol : ∀ a b, ∑ c, (H c a : ℂ) * H c b = if a = b then (q : ℂ) else 0 := by
    intro a b
    have := congrArg (Int.cast : ℤ → ℂ) (hH.sum_col a b)
    push_cast at this
    exact this
  ext ⟨s, a⟩ ⟨t, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Matrix.transpose_apply, bipartiteDouble, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  cases s <;> cases t <;> simp [hrow, hcol]

theorem rank_bipartiteDouble {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H)
    (hq : 0 < q) : (bipartiteDouble H).rank = 2 * q := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : bipartiteDouble H * ((q : ℂ)⁻¹ • (bipartiteDouble H)ᵀ) = 1 := by
    rw [Matrix.mul_smul, bipartiteDouble_mul_transpose hH, smul_smul, inv_mul_cancel₀ hq',
      one_smul]
  have hunit : IsUnit (bipartiteDouble H) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h1)
  rw [Matrix.rank_of_isUnit _ hunit]
  simp [Fintype.card_prod, Fintype.card_bool]

/-- The bipartite double of a twinned real Hadamard matrix of order `q ≥ 1` (of order `4q`) has
rank `2q`. -/
theorem rank_twinnedDouble {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H) (hq : 0 < q) :
    ((twinnedDouble H).map (Int.cast : ℤ → ℂ)).rank = 2 * q := by
  apply le_antisymm
  · rw [twinnedDouble_eq, ← rank_bipartiteDouble hH hq]
    calc (twinSign q * bipartiteDouble H * (twinSign q)ᵀ).rank
        ≤ (twinSign q * bipartiteDouble H).rank := rank_mul_le_left _ _
      _ ≤ (bipartiteDouble H).rank := rank_mul_le_right _ _
  · have e : twinFalse q * ((twinnedDouble H).map (Int.cast : ℤ → ℂ)) * (twinFalse q)ᵀ =
        bipartiteDouble H := by
      rw [twinnedDouble_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, twinFalse_mul_twinSign,
        Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, twinFalse_mul_twinSign,
        Matrix.transpose_one, Matrix.mul_one]
    rw [← rank_bipartiteDouble hH hq, ← e]
    calc (twinFalse q * ((twinnedDouble H).map (Int.cast : ℤ → ℂ)) * (twinFalse q)ᵀ).rank
        ≤ (twinFalse q * ((twinnedDouble H).map (Int.cast : ℤ → ℂ))).rank :=
          rank_mul_le_left _ _
      _ ≤ ((twinnedDouble H).map (Int.cast : ℤ → ℂ)).rank := rank_mul_le_right _ _

theorem twinnedDouble_entry {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H)
    (x y : Colour q) :
    ((twinnedDouble H).map (Int.cast : ℤ → ℂ)) x y = 0 ∨
      ((twinnedDouble H).map (Int.cast : ℤ → ℂ)) x y = 1 ∨
      ((twinnedDouble H).map (Int.cast : ℤ → ℂ)) x y = -1 := by
  simp only [Matrix.map_apply, twinnedDouble]
  split_ifs with h1 h2
  · left; simp
  · rcases hH.entry x.2.1 y.2.1 with e | e <;>
      rcases neg_one_pow_eq_or ℤ (x.2.2.toNat + y.2.2.toNat) with s | s <;>
      simp [e, s]
  · rcases hH.entry y.2.1 x.2.1 with e | e <;>
      rcases neg_one_pow_eq_or ℤ (x.2.2.toNat + y.2.2.toNat) with s | s <;>
      simp [e, s]

theorem twinnedDouble_row_ne_zero {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H)
    (hq : 0 < q) (x : Colour q) : ((twinnedDouble H).map (Int.cast : ℤ → ℂ)) x ≠ 0 := by
  intro h
  have h0 := congrFun h (!x.1, ⟨0, hq⟩, false)
  have hne : x.1 ≠ !x.1 := by cases x.1 <;> decide
  simp only [Matrix.map_apply, twinnedDouble, hne, ite_false, Pi.zero_apply] at h0
  split_ifs at h0
  · rcases hH.entry x.2.1 ⟨0, hq⟩ with e | e <;> simp [e] at h0
  · rcases hH.entry ⟨0, hq⟩ x.2.1 with e | e <;> simp [e] at h0

/-- The bipartite double of the twinned Paley matrix of order twelve, a symmetric matrix of
order 48, over `ℂ`. -/
abbrev paleyTwinnedDouble : Matrix (Colour 12) (Colour 12) ℂ :=
  (twinnedDouble SymPlGH.Paper.RealHadamard.paley).map (Int.cast : ℤ → ℂ)

/-- The bipartite double of the twinned Paley matrix of order twelve has rank 24. -/
theorem rank_paleyTwinnedDouble : paleyTwinnedDouble.rank = 24 :=
  rank_twinnedDouble SymPlGH.Paper.RealHadamard.paley_isRealHadamard (by norm_num)

/-- Two rows of the bipartite double of the twinned Paley matrix are proportional only if they
are equal or opposite. -/
theorem paleyTwinnedDouble_rows_proportional {x y : Colour 12} {a : ℂ}
    (h : paleyTwinnedDouble x = a • paleyTwinnedDouble y) :
    paleyTwinnedDouble x = paleyTwinnedDouble y ∨
      paleyTwinnedDouble x = -paleyTwinnedDouble y := by
  have hH := SymPlGH.Paper.RealHadamard.paley_isRealHadamard
  have hy := twinnedDouble_row_ne_zero hH (by norm_num) y
  have hx := twinnedDouble_row_ne_zero hH (by norm_num) x
  have ha : a ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h)
  rcases eq_one_or_neg_one_of_signRows (i := x) (twinnedDouble_entry hH) hy ha
      (fun j => congrFun h j) with e | e
  · left; rw [h, e, one_smul]
  · right; rw [h, e, neg_one_smul]

/-- **The instance.** If `M G Mᵀ` is the bipartite double of the twinned Paley matrix of order
twelve, then for every even `n ≥ 48` the sum of the `n`-th tensor powers of the rows of `M` has
rank at least 24. -/
theorem twentyFour_le_rank_tensorPowerSum {C : Type} [Fintype C] {M : Matrix (Colour 12) C ℂ}
    {G : Matrix C C ℂ} (h : M * G * Mᵀ = paleyTwinnedDouble) {n : ℕ} (hn : Even n)
    (h48 : 48 ≤ n) : 24 ≤ (tensorPowerSum M n).rank := by
  have hH := SymPlGH.Paper.RealHadamard.paley_isRealHadamard
  have hcard : Fintype.card (Colour 12) = 48 := by simp [Colour, Fintype.card_prod]
  have := (rank_tensorPowerSum_eq_of_signRows h (twinnedDouble_row_ne_zero hH (by norm_num))
    (twinnedDouble_entry hH) hn (by omega)).2
  rwa [rank_paleyTwinnedDouble] at this

end TwinnedDouble

section Counterexample

/-- The basis vector `e_{ab}` of `ℂ^{2×2}`. -/
abbrev e (a b : Fin 2) : Fin 2 × Fin 2 → ℂ := Pi.single (a, b) 1

/-- Four rows `e₀₀ + e₀₁`, `e₀₀ - e₀₁`, `e₁₁`, `-e₁₁`. -/
def counterexample : Matrix (Fin 4) (Fin 2 × Fin 2) ℂ :=
  ![e 0 0 + e 0 1, e 0 0 - e 0 1, e 1 1, -e 1 1]

/-- The first two rows of `counterexample`. -/
def counterexampleHead : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ := ![e 0 0 + e 0 1, e 0 0 - e 0 1]

/-- The three rows `e₀₀ + e₀₁`, `e₀₀ - e₀₁`, `e₁₁`. -/
def counterexampleThree : Fin 3 → Fin 2 × Fin 2 → ℂ := ![e 0 0 + e 0 1, e 0 0 - e 0 1, e 1 1]

theorem linearIndependent_counterexampleThree : LinearIndependent ℂ counterexampleThree := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h00 := congrFun hg (0, 0)
  have h01 := congrFun hg (0, 1)
  have h11 := congrFun hg (1, 1)
  simp [Fin.sum_univ_three, counterexampleThree, e] at h00 h01 h11
  intro i
  fin_cases i
  · simp; linear_combination (h00 + h01) / 2
  · simp; linear_combination (h00 - h01) / 2
  · simpa using h11

/-- The four rows `e₀₀ + e₀₁`, `e₀₀ - e₀₁`, `e₁₁`, `-e₁₁` have rank 3. -/
theorem counterexample_rank : counterexample.rank = 3 := by
  rw [← Matrix.rank_transpose, ← Matrix.cRank_toNat_eq_rank, Matrix.cRank_toNat_eq_finrank,
    Matrix.col_transpose]
  have hspan : span ℂ (Set.range counterexample.row) = span ℂ (Set.range counterexampleThree) := by
    apply le_antisymm
    · rw [span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact subset_span ⟨0, rfl⟩
      · exact subset_span ⟨1, rfl⟩
      · exact subset_span ⟨2, rfl⟩
      · exact neg_mem (subset_span ⟨2, rfl⟩)
    · apply span_mono
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [hspan, finrank_span_eq_card linearIndependent_counterexampleThree, Fintype.card_fin]

theorem tensorPowerSum_counterexample {n : ℕ} (hn : Odd n) :
    tensorPowerSum counterexample n = tensorPowerSum counterexampleHead n := by
  have hp : (-1 : ℂ) ^ (n - 1) = 1 := by
    apply Even.neg_one_pow
    obtain ⟨k, rfl⟩ := hn
    exact ⟨k, by omega⟩
  ext j f
  simp only [tensorPowerSum, Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_two,
    counterexample, counterexampleHead]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.neg_apply, Finset.prod_neg,
    Finset.card_univ, Fintype.card_fin, hp]
  ring

/-- At every odd `n`, the sum of the `n`-th tensor powers of the four rows has rank at most 2. -/
theorem counterexample_rank_tensorPowerSum_le {n : ℕ} (hn : Odd n) :
    (tensorPowerSum counterexample n).rank ≤ 2 := by
  rw [tensorPowerSum_counterexample hn]
  exact (rank_tensorPowerSum_le counterexampleHead n).trans
    ((Matrix.rank_le_card_height counterexampleHead).trans (by simp))

/-- "Infinitely many arities" cannot be strengthened to every arity: at every odd `n` the rank
of the sum of tensor powers of the four rows differs from their rank. -/
theorem counterexample_rank_tensorPowerSum_ne {n : ℕ} (hn : Odd n) :
    (tensorPowerSum counterexample n).rank ≠ counterexample.rank := by
  have := counterexample_rank_tensorPowerSum_le hn
  rw [counterexample_rank]
  omega

end Counterexample

end SymPlGH.Paper.TensorPowerRank
