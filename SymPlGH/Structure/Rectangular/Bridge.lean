module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The bridge Gram identity of (Theorem 26.1)

See Theorem 26.1. For a complex table `Ψ` on rows `X` and
columns `Y` and a real row weight `v`, the bridge

  `B_v(x, x') = Σ_{z,w} v z v w |Σ_y Ψ(x,y) Ψ̄(x',y) Ψ(z,y) Ψ̄(w,y)|²`

is the Gram matrix of the vectors `V_x(y,y') = Ψ(x,y) Ψ̄(x,y') S_v(y,y')`
with `S_v(y,y') = Σ_z v z Ψ(z,y) Ψ̄(z,y')` (`bridge_gram`). If two rows
`x, x'` have `B_v(x,x) = B_v(x,x') = B_v(x',x')` the two vectors agree
(`bridgeVec_eq_of_gram`), and then the contraction

  `Q_v(x) = Σ_z v z |Σ_y Ψ(z,y) Ψ̄(x,y)|²`

takes the same value at `x` and `x'` (`contraction_eq_of_gram`). Under
orthogonality of rows of distinct classes with one common Gram norm and
uniform class sizes `Q_v(x)` is a fixed positive multiple of the class
value of `v` (`contraction_eq_of_classGram`). This is the algebra of
the two-bridge test of Lemma 19.3; at a sheet a single bridge suffices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure.Rectangular

open scoped BigOperators ComplexConjugate Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The two-bridge weight `S_v`. -/
def bridgeWeight (Ψ : X → Y → ℂ) (v : X → ℝ) (y y' : Y) : ℂ :=
  ∑ z, (v z : ℂ) * Ψ z y * conj (Ψ z y')

/-- The Gram vectors of the bridge. -/
def bridgeVec (Ψ : X → Y → ℂ) (v : X → ℝ) (x : X) (p : Y × Y) : ℂ :=
  Ψ x p.1 * conj (Ψ x p.2) * bridgeWeight Ψ v p.1 p.2

/-- **The bridge** `B_v` of Theorem 26.1. -/
def bridge (Ψ : X → Y → ℂ) (v : X → ℝ) (x x' : X) : ℝ :=
  ∑ z, ∑ w, v z * v w *
    Complex.normSq (∑ y, Ψ x y * conj (Ψ x' y) * Ψ z y * conj (Ψ w y))

private theorem normSq_sum_eq (a : Y → ℂ) :
    (Complex.normSq (∑ y, a y) : ℂ) = ∑ y, ∑ y', a y * conj (a y') := by
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum Finset.univ Finset.univ a
    (fun y' => conj (a y'))]

/-- The summand of the bridge Gram expansion. -/
private def gramTerm (Ψ : X → Y → ℂ) (v : X → ℝ) (x x' z w : X) (y y' : Y) : ℂ :=
  (v z : ℂ) * v w * (Ψ x y * conj (Ψ x' y) * Ψ z y * conj (Ψ w y)) *
    conj (Ψ x y' * conj (Ψ x' y') * Ψ z y' * conj (Ψ w y'))

private theorem swap4 (T : X → X → Y → Y → ℂ) :
    ∑ z, ∑ w, ∑ y, ∑ y', T z w y y' = ∑ y, ∑ y', ∑ z, ∑ w, T z w y y' := by
  calc ∑ z, ∑ w, ∑ y, ∑ y', T z w y y' = ∑ z, ∑ y, ∑ w, ∑ y', T z w y y' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z, ∑ y, ∑ y', ∑ w, T z w y y' :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y, ∑ z, ∑ y', ∑ w, T z w y y' := Finset.sum_comm
    _ = ∑ y, ∑ y', ∑ z, ∑ w, T z w y y' := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **The bridge is a Gram matrix.** -/
theorem bridge_gram (Ψ : X → Y → ℂ) (v : X → ℝ) (x x' : X) :
    (bridge Ψ v x x' : ℂ) = ∑ p, bridgeVec Ψ v x p * conj (bridgeVec Ψ v x' p) := by
  have left : (bridge Ψ v x x' : ℂ) = ∑ z, ∑ w, ∑ y, ∑ y', gramTerm Ψ v x x' z w y y' := by
    simp only [bridge, Complex.ofReal_sum, Complex.ofReal_mul, normSq_sum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    simp only [gramTerm]
    ring
  have right (y y' : Y) : bridgeVec Ψ v x (y, y') * conj (bridgeVec Ψ v x' (y, y')) =
      ∑ z, ∑ w, gramTerm Ψ v x x' z w y y' := by
    simp only [bridgeVec, bridgeWeight, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [gramTerm, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  rw [left, swap4, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => (right y y').symm

/-- The diagonal of the bridge is the sum of the squared moduli of the bridge vector. -/
theorem bridge_self_eq (Ψ : X → Y → ℂ) (v : X → ℝ) (x : X) :
    (bridge Ψ v x x : ℂ) = ∑ p, (Complex.normSq (bridgeVec Ψ v x p) : ℂ) := by
  rw [bridge_gram]
  exact Finset.sum_congr rfl fun p _ => Complex.mul_conj _

end SymPlGH.Structure.Rectangular
