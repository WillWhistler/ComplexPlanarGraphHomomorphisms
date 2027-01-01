module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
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
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Values of small plane gadgets

The values, for a matrix `M` over a commutative ring, of the plane gadgets with two terminals used
in Section 46.4 of the paper: `K₄` less the edge between the terminals, the wheel with four
spokes, and the cube with its terminals adjacent or opposite on a face. That these are values of
plane gadgets, with their terminals on the outer face, is proved in `Gadgets`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

variable {C K : Type} [Fintype C] [CommRing K] (M : Matrix C C K)

/-- The value of `K₄` less the edge between the terminals `x₀, x₁`: inner vertices `u` (joined to
`x₀, x₁, v` by `a, c, e` edges, with `l` loops) and `v` (joined to `x₀, x₁` by `b, d` edges,
with `l'` loops). -/
def bridgeValue (a b c d e l l' : ℕ) (x : Fin 2 → C) : K :=
  ∑ v, (∑ u, M (x 0) u ^ a * M (x 1) u ^ c * M v u ^ e * M u u ^ l) *
    (M (x 0) v ^ b * M (x 1) v ^ d * M v v ^ l')

/-- The value of the wheel with four spokes, rim `x₀ x₁ u w`, hub `h`, terminals `x₀, x₁`:
multiplicities `m₀₁` of `x₀x₁`, `m₀₃` of `x₀w`, `m₀₄` of `x₀h`, `m₁₂` of `x₁u`, `m₁₄` of `x₁h`,
`m₂₃` of `uw`, `m₂₄` of `uh`, `m₃₄` of `wh`. -/
def wheelValue (m01 m03 m04 m12 m14 m23 m24 m34 : ℕ) (x : Fin 2 → C) : K :=
  M (x 0) (x 1) ^ m01 *
    ∑ h, (∑ w, M (x 0) w ^ m03 * M h w ^ m34 * M w w ^ 0 *
        ∑ u, M (x 1) u ^ m12 * M h u ^ m24 * M w u ^ m23 * M u u ^ 0) *
      (M (x 1) h ^ m14 * M (x 0) h ^ m04 * M h h ^ 0)

/-- The path `p₀ p₃ p₂ p₁` along the boundary, with `l` loops at `p₃`. -/
def startValue (a e b l : ℕ) (p : Fin 4 → C) : K :=
  M (p 1) (p 2) ^ b * M (p 2) (p 3) ^ e * M (p 3) (p 0) ^ a * M (p 3) (p 3) ^ l

/-- One ladder step, as a function. -/
def ladderValue (f : (Fin 4 → C) → K) (a b e l₀ l₁ : ℕ) (p : Fin 4 → C) : K :=
  ∑ t₀, (∑ t₁, f ![p 0, p 1, t₁, t₀] * (M t₁ (p 2) ^ b * M (p 2) (p 2) ^ l₁)) *
    (M (p 2) (p 3) ^ e * M t₀ (p 3) ^ a * M (p 3) (p 3) ^ l₀)

/-- The cube, the terminals adjacent: a circular ladder with rungs `x₀x₁`, `u₀u₁`, `v₀v₁`, `w₀w₁`,
all edges simple, with `l` loops at `u₀`. -/
def cubeAdjacentValue (l : ℕ) (x : Fin 2 → C) : K :=
  M (x 0) (x 1) *
    ladderValue M (ladderValue M (ladderValue M (startValue M 1 1 1 l) 1 1 1 0 0) 1 1 1 0 0)
      1 1 0 0 0 ![x 0, x 1, x 1, x 0]

/-- The cube, the terminals `x₀, x₁` opposite on the face `x₀ u x₁ w`: a circular ladder with rungs
`x₀u`, `v₀v₁`, `y₀y₁` (with one loop at `y₁`), `w x₁` (three edges), and three edges `u x₁`. -/
def cubeFaceValue (x : Fin 2 → C) : K :=
  ∑ u, ∑ w, ladderValue M (ladderValue M
      (fun p => startValue M 1 1 1 0 ![p 0, p 1, p 2, p 3] * M (p 0) (p 1) ^ 1) 1 1 1 0 1)
      1 1 3 0 0 ![x 0, u, x 1, w] * M w (x 0) ^ 1 * M u (x 1) ^ 3

end SymPlGH.Paper.OrderEightFamily
