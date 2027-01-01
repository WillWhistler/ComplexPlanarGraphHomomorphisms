module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Reading the marked trees at the end of the even reduction

Theorem 42.1 and Section 42 (the vanishing condition on trees): at the end only one or two marked trees
remain, joined to old content; each tree is thickened out to its marks and all old wires are cut at its
contour, twice for a returning edge; a tree joining two boundary arcs leaves two regions, one on each
interval, and two trees reaching one boundary arc each leave a single region with the two intervals. The old
content supplies an allowed state `b` on the inputs at that boundary by planar composition; for separate
regions each `b^*` uses only name zero, and for a single region `b^*` on two intervals is a combination of the
indicated `d^*` after decomposition, by the block test at the unit. The scalars give the two forms of the
vanishing condition, so vanishing on their sum suffices.

Maps are matrices on the assignments of words (finite types); the mark colours form a finite
type `M` (the colours of `A_L`) and each name `i` has a finite type of colours `Hc i`. A state of
a one-mark tree on an interval `Y` is a matrix `M × Y`, a state of a two-mark tree on two
intervals a matrix `(M × Y₁) × (M × Y₂)`, and a region map is a matrix on the assignments of the
intervals. An interval word `Y` is decomposed by columns `col b : H_{name b} → Y` (matrices
`Y × H`) and rows `row b : Y → H_{name b}` with `∑_b col b · row b = 1` (`Decomposition`; in the
certificate the rows are the adjoints of the columns). The interval spaces of Section 42 are given
submodules `R₁ i ⊆ A_L H_i` and `R₂ i j ⊆ A_L H_i A_L H_j`; `dstar i j a : H_i H_j → 1` are the
maps `(d^{0,a}_{ij})^*`, written as matrices `H_i × H_j`.

* `TLL`: the certified space of Section 42, with both contour orders of the two intervals.
* `oneTree_mem_TLL`: one marked tree with both marks, each interval closed by a map to the unit
  that uses only name zero, gives a table in `T_LL`.
* `twoTrees_mem_TLL`, `twoTrees_swap_mem_TLL`: two marked trees with one mark each, the two
  intervals closed by one map to the unit that is a combination of the `d^*` after decomposition,
  give a table in `T_LL`.
-/

@[expose] public section

namespace SymPlGH.Decision.Even

open scoped BigOperators

variable {K : Type*} [CommRing K] {ι : Type*} (Hc : ι → Type*) [∀ i, Fintype (Hc i)]

/-- A decomposition of an interval word `Y` into names: columns `col b : H_{name b} → Y` and
rows `row b : Y → H_{name b}` with `∑_b col b · row b = 1`. -/
structure Decomposition (Y : Type*) [Fintype Y] [DecidableEq Y] where
  /-- The multiplicity index. -/
  β : Type
  [fin : Fintype β]
  /-- The name of a summand. -/
  name : β → ι
  /-- The column `H_{name b} → Y`. -/
  col : (b : β) → Matrix Y (Hc (name b)) K
  /-- The row `Y → H_{name b}`. -/
  row : (b : β) → Matrix (Hc (name b)) Y K
  /-- `∑_b col b · row b = 1`. -/
  resolve : ∑ b, col b * row b = 1

attribute [instance] Decomposition.fin

variable {Hc}

open Matrix
open scoped Kronecker

section Spaces

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- **The certified space of Section 42**: `R_{00}` read on the mark colours, plus the spans of the
contractions `x · (d^{0,a}_{ij})^* · yᵀ` of `x ∈ R_i`, `y ∈ R_j`, in both contour orders. Tables
are matrices on the colours of the two marks; `R₁ i ⊆ A_L H_i` holds matrices `M × H_i`,
`R₂ i j ⊆ A_L H_i A_L H_j` matrices `(M × H_i) × (M × H_j)`. -/
def TLL (zero : ι) [Unique (Hc zero)] (R₁ : ∀ i, Submodule K (Matrix M (Hc i) K))
    (R₂ : ∀ i j, Submodule K (Matrix (M × Hc i) (M × Hc j) K))
    (α : ι → ι → Type*) (dstar : ∀ i j, α i j → Matrix (Hc i) (Hc j) K) :
    Submodule K (Matrix M M K) :=
  Submodule.span K
    ({t | ∃ s ∈ R₂ zero zero, t = Matrix.of fun m m' => s (m, default) (m', default)} ∪
      {t | ∃ i j a, ∃ x ∈ R₁ i, ∃ y ∈ R₁ j, t = x * dstar i j a * yᵀ} ∪
      {t | ∃ i j a, ∃ x ∈ R₁ i, ∃ y ∈ R₁ j, t = x * (dstar j i a)ᵀ * yᵀ})

variable {Y₁ Y₂ : Type*} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

omit [Fintype M] [DecidableEq M] in
/-- A state of a one-mark tree on an interval is the sum of its decomposed components. -/
theorem state_eq_sum (Δ : Decomposition (K := K) Hc Y₁) (S : Matrix M Y₁ K) :
    S = ∑ b, (S * (Δ.row b)ᵀ) * (Δ.col b)ᵀ := by
  calc S = S * (∑ b, Δ.col b * Δ.row b)ᵀ := by rw [Δ.resolve, transpose_one, Matrix.mul_one]
    _ = ∑ b, (S * (Δ.row b)ᵀ) * (Δ.col b)ᵀ := by
      rw [transpose_sum, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [transpose_mul, Matrix.mul_assoc]

variable (zero : ι) [Unique (Hc zero)] (R₁ : ∀ i, Submodule K (Matrix M (Hc i) K))
    (R₂ : ∀ i j, Submodule K (Matrix (M × Hc i) (M × Hc j) K))
    (α : ι → ι → Type*) (dstar : ∀ i j, α i j → Matrix (Hc i) (Hc j) K)

omit [Fintype M] [DecidableEq M] in
/-- **Two marked trees, one region** (Theorem 42.1): states `S₁` on `A_L Y₁` and `S₂` on `A_L Y₂`
whose decomposed components lie in the interval spaces, closed by one map `g` from the two
intervals to the unit whose decomposed blocks are combinations of the `(d^{0,a})^*` (the block
test at the unit), give a table in `T_LL`. -/
theorem twoTrees_mem_TLL (Δ₁ : Decomposition (K := K) Hc Y₁) (Δ₂ : Decomposition (K := K) Hc Y₂)
    (S₁ : Matrix M Y₁ K) (S₂ : Matrix M Y₂ K) (g : Matrix Y₁ Y₂ K)
    (h₁ : ∀ b, S₁ * (Δ₁.row b)ᵀ ∈ R₁ (Δ₁.name b))
    (h₂ : ∀ c, S₂ * (Δ₂.row c)ᵀ ∈ R₁ (Δ₂.name c))
    (hg : ∀ b c, (Δ₁.col b)ᵀ * g * Δ₂.col c ∈
      Submodule.span K (Set.range (dstar (Δ₁.name b) (Δ₂.name c)))) :
    S₁ * g * S₂ᵀ ∈ TLL zero R₁ R₂ α dstar := by
  have expand : S₁ * g * S₂ᵀ = ∑ b, ∑ c,
      (S₁ * (Δ₁.row b)ᵀ) * ((Δ₁.col b)ᵀ * g * Δ₂.col c) * (S₂ * (Δ₂.row c)ᵀ)ᵀ := by
    conv_lhs => rw [state_eq_sum Δ₁ S₁, state_eq_sum Δ₂ S₂]
    rw [transpose_sum, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [expand]
  refine Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun c _ => ?_
  have key : ∀ φ ∈ Submodule.span K (Set.range (dstar (Δ₁.name b) (Δ₂.name c))),
      (S₁ * (Δ₁.row b)ᵀ) * φ * (S₂ * (Δ₂.row c)ᵀ)ᵀ ∈ TLL zero R₁ R₂ α dstar := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨a, rfl⟩ := hφ
      exact Submodule.subset_span (Or.inl (Or.inr ⟨_, _, a, _, h₁ b, _, h₂ c, rfl⟩))
    | zero => simp
    | add φ ψ _ _ hφ hψ => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hφ hψ
    | smul r φ _ hφ =>
      rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ r hφ
  exact key _ (hg b c)

omit [Fintype M] [DecidableEq M] in
/-- The same with the two intervals read in the reverse contour order: the region map
`g : Y₂ Y₁ → 1` has blocks that are combinations of the `(d^{0,a}_{ji})^*`. -/
theorem twoTrees_swap_mem_TLL (Δ₁ : Decomposition (K := K) Hc Y₁) (Δ₂ : Decomposition (K := K) Hc Y₂)
    (S₁ : Matrix M Y₁ K) (S₂ : Matrix M Y₂ K) (g : Matrix Y₂ Y₁ K)
    (h₁ : ∀ b, S₁ * (Δ₁.row b)ᵀ ∈ R₁ (Δ₁.name b))
    (h₂ : ∀ c, S₂ * (Δ₂.row c)ᵀ ∈ R₁ (Δ₂.name c))
    (hg : ∀ c b, (Δ₂.col c)ᵀ * g * Δ₁.col b ∈
      Submodule.span K (Set.range (dstar (Δ₂.name c) (Δ₁.name b)))) :
    S₁ * gᵀ * S₂ᵀ ∈ TLL zero R₁ R₂ α dstar := by
  have expand : S₁ * gᵀ * S₂ᵀ = ∑ b, ∑ c,
      (S₁ * (Δ₁.row b)ᵀ) * ((Δ₂.col c)ᵀ * g * Δ₁.col b)ᵀ * (S₂ * (Δ₂.row c)ᵀ)ᵀ := by
    conv_lhs => rw [state_eq_sum Δ₁ S₁, state_eq_sum Δ₂ S₂]
    rw [transpose_sum, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [expand]
  refine Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun c _ => ?_
  have key : ∀ φ ∈ Submodule.span K (Set.range (dstar (Δ₂.name c) (Δ₁.name b))),
      (S₁ * (Δ₁.row b)ᵀ) * φᵀ * (S₂ * (Δ₂.row c)ᵀ)ᵀ ∈ TLL zero R₁ R₂ α dstar := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨a, rfl⟩ := hφ
      exact Submodule.subset_span (Or.inr ⟨_, _, a, _, h₁ b, _, h₂ c, rfl⟩)
    | zero => simp
    | add φ ψ _ _ hφ hψ =>
      rw [transpose_add, Matrix.mul_add, Matrix.add_mul]; exact add_mem hφ hψ
    | smul r φ _ hφ =>
      rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ r hφ
  exact key _ (hg c b)

/-- A name-zero term of a one-tree state, read on the mark colours, lies in `T_LL`. -/
theorem zeroTerm_mem_TLL {i j : ι} (hi : i = zero) (hj : j = zero) (a : Matrix Unit (Hc i) K)
    (a' : Matrix Unit (Hc j) K) (s : Matrix (M × Hc i) (M × Hc j) K) (hs : s ∈ R₂ i j) :
    (Matrix.of fun m m' => (((1 : Matrix M M K) ⊗ₖ a) * s * ((1 : Matrix M M K) ⊗ₖ a')ᵀ) (m, ()) (m', ())
      : Matrix M M K) ∈ TLL zero R₁ R₂ α dstar := by
  subst hi hj
  have eq : (Matrix.of fun m m' => (((1 : Matrix M M K) ⊗ₖ a) * s * ((1 : Matrix M M K) ⊗ₖ a')ᵀ) (m, ()) (m', ())
      : Matrix M M K) = (a () default * a' () default) •
        (Matrix.of fun m m' => s (m, default) (m', default)) := by
    ext m m'
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
      transpose_apply, Matrix.one_apply, Fintype.sum_unique, Matrix.smul_apply, smul_eq_mul, ite_mul,
      one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [Unique.eq_default]
    ring
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl ⟨s, hs, rfl⟩)))

/-- The components of a two-interval state: `(1 ⊗ row b) S (1 ⊗ row c)ᵀ`. -/
def comp₂ (Δ₁ : Decomposition (K := K) Hc Y₁) (Δ₂ : Decomposition (K := K) Hc Y₂)
    (S : Matrix (M × Y₁) (M × Y₂) K) (b : Δ₁.β) (c : Δ₂.β) :
    Matrix (M × Hc (Δ₁.name b)) (M × Hc (Δ₂.name c)) K :=
  ((1 : Matrix M M K) ⊗ₖ Δ₁.row b) * S * ((1 : Matrix M M K) ⊗ₖ Δ₂.row c)ᵀ

omit [Fintype M] in
/-- The Kronecker product of the identity with a sum is the sum of the Kronecker products. -/
theorem one_kronecker_sum {β' : Type*} [Fintype β'] {A B : Type*} (f : β' → Matrix A B K) :
    (1 : Matrix M M K) ⊗ₖ (∑ b, f b) = ∑ b, (1 : Matrix M M K) ⊗ₖ f b := by
  ext ⟨m, x⟩ ⟨m', y⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- A two-interval state is the sum of its decomposed components. -/
theorem state₂_eq_sum (Δ₁ : Decomposition (K := K) Hc Y₁) (Δ₂ : Decomposition (K := K) Hc Y₂)
    (S : Matrix (M × Y₁) (M × Y₂) K) :
    S = ∑ b, ∑ c, ((1 : Matrix M M K) ⊗ₖ Δ₁.col b) * comp₂ Δ₁ Δ₂ S b c *
      ((1 : Matrix M M K) ⊗ₖ Δ₂.col c)ᵀ := by
  have one₁ : (1 : Matrix (M × Y₁) (M × Y₁) K) =
      ∑ b, ((1 : Matrix M M K) ⊗ₖ Δ₁.col b) * ((1 : Matrix M M K) ⊗ₖ Δ₁.row b) := by
    rw [← one_kronecker_one, ← Δ₁.resolve, one_kronecker_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have one₂ : (1 : Matrix (M × Y₂) (M × Y₂) K) =
      ∑ c, ((1 : Matrix M M K) ⊗ₖ Δ₂.col c) * ((1 : Matrix M M K) ⊗ₖ Δ₂.row c) := by
    rw [← one_kronecker_one, ← Δ₂.resolve, one_kronecker_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_kronecker_mul, Matrix.one_mul]
  calc S = (1 : Matrix (M × Y₁) (M × Y₁) K) * S * (1 : Matrix (M × Y₂) (M × Y₂) K)ᵀ := by
          rw [transpose_one, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by
      rw [one₁]
      conv_lhs => rw [one₂]
      rw [Matrix.sum_mul, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [transpose_sum, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [comp₂, transpose_mul, Matrix.mul_assoc]

/-- **One marked tree, two regions** (Theorem 42.1): a state `S` on `A_L Y₁ A_L Y₂` whose decomposed
components lie in the interval spaces, each interval closed by a map to the unit that vanishes on
every summand of nonzero name (for separate regions each `b^*` uses only name zero), gives a table
in `T_LL`. -/
theorem oneTree_mem_TLL (Δ₁ : Decomposition (K := K) Hc Y₁) (Δ₂ : Decomposition (K := K) Hc Y₂)
    (S : Matrix (M × Y₁) (M × Y₂) K) (g₁ : Matrix Unit Y₁ K) (g₂ : Matrix Unit Y₂ K)
    (hS : ∀ b c, comp₂ Δ₁ Δ₂ S b c ∈ R₂ (Δ₁.name b) (Δ₂.name c))
    (hg₁ : ∀ b, Δ₁.name b ≠ zero → g₁ * Δ₁.col b = 0)
    (hg₂ : ∀ c, Δ₂.name c ≠ zero → g₂ * Δ₂.col c = 0) :
    (Matrix.of fun m m' => (((1 : Matrix M M K) ⊗ₖ g₁) * S * ((1 : Matrix M M K) ⊗ₖ g₂)ᵀ) (m, ()) (m', ())
      : Matrix M M K) ∈ TLL zero R₁ R₂ α dstar := by
  have expand : ((1 : Matrix M M K) ⊗ₖ g₁) * S * ((1 : Matrix M M K) ⊗ₖ g₂)ᵀ = ∑ b, ∑ c,
      ((1 : Matrix M M K) ⊗ₖ (g₁ * Δ₁.col b)) * comp₂ Δ₁ Δ₂ S b c *
        ((1 : Matrix M M K) ⊗ₖ (g₂ * Δ₂.col c))ᵀ := by
    conv_lhs => rw [state₂_eq_sum Δ₁ Δ₂ S]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Matrix.one_mul (1 : Matrix M M K), mul_kronecker_mul, mul_kronecker_mul, Matrix.one_mul]
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [expand]
  have eval : (Matrix.of fun m m' => (∑ b, ∑ c, ((1 : Matrix M M K) ⊗ₖ (g₁ * Δ₁.col b)) * comp₂ Δ₁ Δ₂ S b c *
        ((1 : Matrix M M K) ⊗ₖ (g₂ * Δ₂.col c))ᵀ) (m, ()) (m', ()) : Matrix M M K) =
      ∑ b, ∑ c, (Matrix.of fun m m' => (((1 : Matrix M M K) ⊗ₖ (g₁ * Δ₁.col b)) * comp₂ Δ₁ Δ₂ S b c *
        ((1 : Matrix M M K) ⊗ₖ (g₂ * Δ₂.col c))ᵀ) (m, ()) (m', ()) : Matrix M M K) := by
    ext m m'
    simp [Matrix.sum_apply]
  rw [eval]
  refine Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun c _ => ?_
  by_cases hb : Δ₁.name b = zero
  · by_cases hc : Δ₂.name c = zero
    · exact zeroTerm_mem_TLL zero R₁ R₂ α dstar hb hc _ _ _ (hS b c)
    · rw [hg₂ c hc, kronecker_zero, transpose_zero, Matrix.mul_zero]
      convert zero_mem (TLL zero R₁ R₂ α dstar) using 1; ext; rfl
  · rw [hg₁ b hb, kronecker_zero, Matrix.zero_mul, Matrix.zero_mul]
    convert zero_mem (TLL zero R₁ R₂ α dstar) using 1; ext; rfl

end Spaces

end SymPlGH.Decision.Even
