module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.GroupTheory.OrderOfElement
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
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
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The class tests of the integer lift

See Lemma 18.4. The tests are predicates on a finite complex array
`A : Fin l → Fin r → ℂ`, the complex image of a zero-free edge after the
specialization of Lemma 18.4. They use no construction choices:

* `rowLevel A x = ∑ y |A x y|²` is the level `l_x` of Section 20 up to the common
  positive factor `c`, which changes no test;
* proportional classes are compared through the canonical representative
  `rowRep A x`, the least proportional row;
* the phase `rowPhase A x` is the root of unity `ξ_x` of Theorem 20.2, the ratio of
  the normalized row `x` of `B⁰` to the normalized row of its representative;
* `rowProfile A x n` is the coefficient vector `c_{i,n}` of Theorem 20.2, indexed by
  the level value, and `rowProfileValue A x n k` is `F_{i,n}(k)`.

`M1Pass A` is the conjunction of all tests of Theorem 20.2 on both shores; the
column tests are the row tests of the transpose. `LiftPower A k` says that
`k` is a power admissible in Section 20. In ordinary mode the table is symmetric and
the column data coincide with the row data. A computed version of the tests
refines these predicates.
-/

@[expose] public section

namespace SymPlGH.Structure

open scoped BigOperators ComplexConjugate

variable {l r : ℕ}

/-- The transpose of a rectangular complex array. -/
def transposeTable (A : Fin l → Fin r → ℂ) : Fin r → Fin l → ℂ := fun y x => A x y

/-- Two rows are proportional by a nonzero scalar. See Lemma 18.4. -/
def RowsProportional (A : Fin l → Fin r → ℂ) (x x' : Fin l) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ y, A x y = c * A x' y

/-- Every row is proportional to itself. -/
theorem rowsProportional_refl (A : Fin l → Fin r → ℂ) (x : Fin l) :
    RowsProportional A x x :=
  ⟨1, one_ne_zero, fun _ => (one_mul _).symm⟩

/-- Row proportionality is symmetric. -/
theorem rowsProportional_symm {A : Fin l → Fin r → ℂ} {x x' : Fin l}
    (h : RowsProportional A x x') : RowsProportional A x' x := by
  obtain ⟨c, hc, hrow⟩ := h
  refine ⟨c⁻¹, inv_ne_zero hc, fun y => ?_⟩
  rw [hrow y, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Row proportionality is transitive. -/
theorem rowsProportional_trans {A : Fin l → Fin r → ℂ} {x x' x'' : Fin l}
    (h : RowsProportional A x x') (h' : RowsProportional A x' x'') :
    RowsProportional A x x'' := by
  obtain ⟨c, hc, hrow⟩ := h
  obtain ⟨c', hc', hrow'⟩ := h'
  refine ⟨c * c', mul_ne_zero hc hc', fun y => ?_⟩
  rw [hrow y, hrow' y, mul_assoc]

/-- The canonical representative of the class of a row: its least
proportional row. -/
noncomputable def rowRep (A : Fin l → Fin r → ℂ) (x : Fin l) : Fin l := by
  classical
  exact (Finset.univ.filter (RowsProportional A x)).min'
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rowsProportional_refl A x⟩⟩

/-- Every row is proportional to the row of its representative. -/
theorem rowsProportional_rowRep (A : Fin l → Fin r → ℂ) (x : Fin l) :
    RowsProportional A x (rowRep A x) := by
  classical
  unfold rowRep
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

/-- Proportional rows have the same representative. -/
theorem rowRep_eq_of_proportional {A : Fin l → Fin r → ℂ} {x x' : Fin l}
    (h : RowsProportional A x x') : rowRep A x = rowRep A x' := by
  classical
  unfold rowRep
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hz => rowsProportional_trans (rowsProportional_symm h) hz,
    fun hz => rowsProportional_trans h hz⟩

/-- Two rows are proportional exactly when they have the same representative. -/
theorem rowsProportional_iff_rowRep_eq (A : Fin l → Fin r → ℂ) (x x' : Fin l) :
    RowsProportional A x x' ↔ rowRep A x = rowRep A x' := by
  refine ⟨rowRep_eq_of_proportional, fun h => ?_⟩
  exact rowsProportional_trans (rowsProportional_rowRep A x)
    (h ▸ rowsProportional_symm (rowsProportional_rowRep A x'))

/-- The number of proportional row classes. -/
noncomputable def rowClassCount (A : Fin l → Fin r → ℂ) : ℕ := by
  classical
  exact (Finset.univ.image (rowRep A)).card

/-- The level `∑_y |A x y|²` of a row (Lemma 18.4 without the factor `c`). -/
noncomputable def rowLevel (A : Fin l → Fin r → ℂ) (x : Fin l) : ℝ :=
  ∑ y, Complex.normSq (A x y)

/-- The ratio of a row to another, read through the Hermitian product.
For proportional rows of nonzero level it is the proportionality constant. -/
noncomputable def rowRatio (A : Fin l → Fin r → ℂ) (x x' : Fin l) : ℂ :=
  (∑ y, A x y * conj (A x' y)) / (rowLevel A x' : ℂ)

/-- The phase `ξ_x` of Theorem 20.2: the ratio of the normalized row
`B⁰(x, ·)` to the normalized row of the class representative. -/
noncomputable def rowPhase (A : Fin l → Fin r → ℂ) (x : Fin l) : ℂ :=
  rowRatio A x (rowRep A x) *
    (Real.sqrt (rowLevel A (rowRep A x) / rowLevel A x) : ℂ)

/-- The coefficient vector `c_{i,n}` of Theorem 20.2 at the class of `x`,
as a function of the level value. -/
noncomputable def rowProfile (A : Fin l → Fin r → ℂ) (x : Fin l) (n : ℕ) : ℝ → ℂ := by
  classical
  exact fun level => ∑ x', if RowsProportional A x' x ∧ rowLevel A x' = level then
    rowPhase A x' ^ n else 0

/-- The value `F_{i,n}(k) = ∑_l c_{i,n}(l) l^k` of Theorem 20.2 at the class
of `x`, summed over the colours of the class. -/
noncomputable def rowProfileValue (A : Fin l → Fin r → ℂ) (x : Fin l) (n k : ℕ) : ℂ := by
  classical
  exact ∑ x', if RowsProportional A x' x then rowPhase A x' ^ n * (rowLevel A x' : ℂ) ^ k else 0

/-- A root of unity or zero. -/
def IsTorsionOrZero (ω : ℂ) : Prop := ω = 0 ∨ ∃ k : ℕ, 0 < k ∧ ω ^ k = 1

/-- The profile law of Theorem 20.2 on the rows: at each residue either every
coefficient vector vanishes or all are multiples of one nonzero vector by
roots of unity or zero. Quantifying over all `n : ℕ` covers every residue
of every period. -/
def RowProfileLaw (A : Fin l → Fin r → ℂ) : Prop :=
  ∀ n : ℕ, (∀ x, rowProfile A x n = 0) ∨
    ∃ c : ℝ → ℂ, c ≠ 0 ∧ ∀ x, ∃ ω : ℂ, IsTorsionOrZero ω ∧ rowProfile A x n = ω • c

/-- The rank test of Theorem 19.7: equal numbers of row and column classes,
and an invertible class quotient, equivalently rank equal to that number. -/
def RankTest (A : Fin l → Fin r → ℂ) : Prop :=
  rowClassCount A = rowClassCount (transposeTable A) ∧
    (Matrix.of A).rank = rowClassCount A

/-- All the tests of Theorem 20.2 on both shores. -/
def M1Pass (A : Fin l → Fin r → ℂ) : Prop :=
  RankTest A ∧ RowProfileLaw A ∧ RowProfileLaw (transposeTable A)

/-- The profile laws on both shores: the tests of `M1Pass` other than the rank test. -/
def ProfileLaws (A : Fin l → Fin r → ℂ) : Prop :=
  RowProfileLaw A ∧ RowProfileLaw (transposeTable A)

theorem M1Pass.profileLaws {A : Fin l → Fin r → ℂ} (h : M1Pass A) : ProfileLaws A := h.2

/-- A row residue is active if its coefficient vector is nonzero. -/
def RowActive (A : Fin l → Fin r → ℂ) (x : Fin l) (n : ℕ) : Prop :=
  rowProfile A x n ≠ 0

/-- Lemma 20.5: the power `k` is positive and every active profile on
either shore stays nonzero at `k`. -/
def LiftPower (A : Fin l → Fin r → ℂ) (k : ℕ) : Prop :=
  0 < k ∧ (∀ x n, RowActive A x n → rowProfileValue A x n k ≠ 0) ∧
    ∀ y n, RowActive (transposeTable A) y n → rowProfileValue (transposeTable A) y n k ≠ 0

/-- The number of rows proportional to `x`. -/
noncomputable def rowClassSize (A : Fin l → Fin r → ℂ) (x : Fin l) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x' => RowsProportional A x' x)).card

/-- Proportional rows differ by a root of unity. -/
def RowTwinRatiosTorsion (A : Fin l → Fin r → ℂ) : Prop :=
  ∀ x x' (c : ℂ), (∀ y, A x y = c * A x' y) → IsOfFinOrder c

/-- The edge reached by the lift: the input of Section 40 and of the grid
theorem (Theorem 24.2). Both shores are inhabited, the table is zero-free, the
proportional classes on each shore have one size, the rank test holds, twin
ratios are roots of unity, and up to one nonzero scalar every entry phase is
a root of unity. -/
def LiftedTable (A : Fin l → Fin r → ℂ) : Prop :=
  0 < l ∧ 0 < r ∧ (∀ x y, A x y ≠ 0) ∧
    (∀ x x', rowClassSize A x = rowClassSize A x') ∧
    (∀ y y', rowClassSize (transposeTable A) y = rowClassSize (transposeTable A) y') ∧
    RankTest A ∧ RowTwinRatiosTorsion A ∧ RowTwinRatiosTorsion (transposeTable A) ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x y, IsOfFinOrder (A x y / c / (‖A x y / c‖ : ℂ))

end SymPlGH.Structure
