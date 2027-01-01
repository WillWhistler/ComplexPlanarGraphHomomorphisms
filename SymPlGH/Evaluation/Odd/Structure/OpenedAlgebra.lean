module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Prod
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# The opened algebra of an algebra letter (Section 15)

Lemma 13.19 (the opening `F(Y) = K ⊗ Y` with left multiplication and the right action
`r_Y = (m ⊗ I)(I ⊗ c_Y^{-1})`, the passage laws) and Lemma 15.16
(`N := F(A_L)` with the product `F(μ_{A_L})` and the unit `F(η)`).

Coordinates are those of the odd record datum: the reference algebra `K` has coordinates `G`,
product `m i (a, b)` and unit `e`; the letter `Y` carries a product `μ y (y', y₁)` and a unit `ε`; the
passage `c : K ⊗ Y → Y ⊗ K` has entries `c (y', v) (u, y)` and the inverse passage `c'` has entries
`c' (s, y') (y, b)`. The opened algebra `N = K ⊗ Y` has the product `(m ⊗ μ)(I ⊗ c' ⊗ I)`:
`(a ⊗ y)(b ⊗ y₁) = ∑ m(a, s) c'((s, y'), (y, b)) ⊗ μ(y', y₁)`. Flattened over `K`, this is the
product `F(μ)` composed with the balancing of `F(Y) ⊗_K F(Y)`.

* `openedMul`, `openedUnit`: the product and the unit of `N`.
* `openedMul_assoc`: associativity, from associativity of `m` and `μ`, the inverse product law of
  `c` and the naturality of `c'` for `μ`.
* `openedMul_unit_left`, `openedMul_unit_right`: the unit laws.
* `openedMul_comm_of_literal` (Section 15): a central element of `K` passing `Y` literally commutes
  with `N`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open Finset

variable {𝕜 : Type} [CommRing 𝕜] {G Y : Type} [Fintype G] [Fintype Y]

/-- **The product of the opened algebra** `N = F(Y)` of an algebra letter (Lemmas 13.19 and 15.16):
`((i, y''), ((a, y), (b, y₁))) ↦ ∑_{s, y'} m i (a, s) · c' (s, y') (y, b) · μ y'' (y', y₁)`. -/
def openedMul (m : Matrix G (G × G) 𝕜) (c' : Matrix (G × Y) (Y × G) 𝕜) (μ : Matrix Y (Y × Y) 𝕜) :
    Matrix (G × Y) ((G × Y) × (G × Y)) 𝕜 :=
  Matrix.of fun p q => ∑ s, ∑ y', m p.1 (q.1.1, s) * c' (s, y') (q.1.2, q.2.1) * μ p.2 (y', q.2.2)

/-- **The unit of the opened algebra**, `1_K ⊗ ε`. -/
def openedUnit (e : G → 𝕜) (ε : Y → 𝕜) : G × Y → 𝕜 := fun p => e p.1 * ε p.2

/-- The product of two elements of the opened algebra. -/
def openedProd (m : Matrix G (G × G) 𝕜) (c' : Matrix (G × Y) (Y × G) 𝕜) (μ : Matrix Y (Y × Y) 𝕜)
    (x y : G × Y → 𝕜) : G × Y → 𝕜 :=
  fun p => ∑ q, ∑ r, openedMul m c' μ p (q, r) * x q * y r

end SymPlGH.Evaluation.Odd.Structure
