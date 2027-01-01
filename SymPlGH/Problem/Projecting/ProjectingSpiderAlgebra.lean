module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# The finite-sum algebra of projecting-half spiders

The normalized triangle kernel is the sum of
three factors in a pair of dual bases. Orthogonality fuses an output
of a spider with the kernel's inner leg. The column-sum condition
handles a spider with no output, corresponding to an isolated column
vertex in the graph compiler.

The hypotheses state exactly the two basis identities used below.
They do not assert that an arbitrary symmetric Hadamard matrix supplies
such a basis.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open scoped BigOperators

variable {K : Type} [CommSemiring K] {q : ℕ}

/-- A forward basis and its dual evaluation basis. -/
structure BasisPair (K : Type) [CommSemiring K] (q : ℕ) where
  forward : Fin q → Fin q → K
  dual : Fin q → Fin q → K
  orthogonal : ∀ r s : Fin q,
    (∑ y : Fin q, forward y r * dual y s) =
      if r = s then 1 else 0
  columnSum : ∀ r : Fin q,
    (∑ y : Fin q, forward y r) = 1

variable (B : BasisPair K q)

/-- The normalized conjugate triangle, with one inner leg and two
ordered outer legs. -/
def BasisPair.triangle (inner first second : Fin q) : K :=
  ∑ r : Fin q,
    B.dual inner r * B.forward first r * B.forward second r

/-- The tensor contributed by a column vertex with field `g` and
one ordered list of adjacent row colours. -/
def BasisPair.spider (g : Fin q → K) (outer : List (Fin q)) : K :=
  ∑ r : Fin q,
    g r * (outer.map (fun colour => B.forward colour r)).prod

/-- The spider with no legs is the sum of the weight. -/
@[simp] theorem spider_nil (g : Fin q → K) :
    B.spider g [] = ∑ r : Fin q, g r := by
  simp [BasisPair.spider]

/-- The spider on a single colour is the forward transform of the weight at that colour. -/
@[simp] theorem spider_singleton
    (g : Fin q → K) (colour : Fin q) :
    B.spider g [colour] =
      ∑ r : Fin q, g r * B.forward colour r := by
  simp [BasisPair.spider]

private theorem inner_triangle_sum
    (r first second : Fin q) :
    (∑ inner : Fin q,
      B.forward inner r * B.triangle inner first second) =
        B.forward first r * B.forward second r := by
  classical
  unfold BasisPair.triangle
  calc
    (∑ inner : Fin q,
        B.forward inner r *
          (∑ s : Fin q,
            B.dual inner s * B.forward first s *
              B.forward second s)) =
      ∑ s : Fin q,
        (∑ inner : Fin q,
          B.forward inner r * B.dual inner s) *
            (B.forward first s * B.forward second s) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro inner _
      ring
    _ = B.forward first r * B.forward second r := by
      simp [B.orthogonal]

/-- One triangle replaces the inner colour by two ordered outer
colours. This is the algebraic step in the spider compiler. -/
theorem fuse (g : Fin q → K) (tail : List (Fin q))
    (first second : Fin q) :
    (∑ inner : Fin q,
      B.spider g (inner :: tail) *
        B.triangle inner first second) =
      B.spider g (first :: second :: tail) := by
  classical
  unfold BasisPair.spider
  simp only [List.map_cons, List.prod_cons]
  calc
    (∑ inner : Fin q,
        (∑ r : Fin q,
          g r * (B.forward inner r *
            (tail.map (fun colour => B.forward colour r)).prod)) *
          B.triangle inner first second) =
      ∑ r : Fin q,
        (g r *
          (tail.map (fun colour => B.forward colour r)).prod) *
          (∑ inner : Fin q,
            B.forward inner r * B.triangle inner first second) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro inner _
      ring
    _ = ∑ r : Fin q,
        g r * (B.forward first r *
          (B.forward second r *
            (tail.map (fun colour => B.forward colour r)).prod)) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [inner_triangle_sum B]
      ring

/-- The empty output of a column vertex is evaluated by the
transformed unary on an isolated vertex. -/
theorem isolated (g : Fin q → K) :
    (∑ colour : Fin q,
      ∑ r : Fin q, B.forward colour r * g r) =
      B.spider g [] := by
  classical
  rw [spider_nil, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.sum_mul, B.columnSum, one_mul]

/-- A chain with at least one outer leg. At every step one triangle
replaces a pair of outer legs by one summed inner leg. -/
def BasisPair.chainFrom (B : BasisPair K q)
    (g : Fin q → K)
    (head : Fin q) : List (Fin q) → K
  | [] => B.spider g [head]
  | next :: tail =>
      ∑ inner : Fin q,
        BasisPair.chainFrom B g inner tail *
          B.triangle inner head next

/-- The degree-zero case is an isolated transformed unary. Positive
arity uses the recursively fused triangle chain. -/
def BasisPair.chain (B : BasisPair K q)
    (g : Fin q → K) :
    List (Fin q) → K
  | [] =>
      ∑ colour : Fin q,
        ∑ r : Fin q, B.forward colour r * g r
  | head :: tail => B.chainFrom g head tail

/-- Give every triangle in a positive-arity chain the same physical
scale `scale`. The base unary and the isolated degree-zero case have
no triangle. -/
def BasisPair.scaledChainFrom (B : BasisPair K q)
    (scale : K) (g : Fin q → K)
    (head : Fin q) : List (Fin q) → K
  | [] => B.spider g [head]
  | next :: tail =>
      ∑ inner : Fin q,
        B.scaledChainFrom scale g inner tail *
          (scale * B.triangle inner head next)

/-- A scaled chain is the scale to the number of tail legs times the spider. -/
theorem scaledChainFrom_eq_pow_spider
    (scale : K) (g : Fin q → K)
    (tail : List (Fin q)) :
    ∀ head : Fin q,
      B.scaledChainFrom scale g head tail =
        scale ^ tail.length * B.spider g (head :: tail) := by
  induction tail with
  | nil =>
      intro head
      simp [BasisPair.scaledChainFrom]
  | cons next tail ih =>
      intro head
      simp only [BasisPair.scaledChainFrom]
      simp_rw [ih]
      calc
        (∑ inner : Fin q,
          (scale ^ tail.length *
            B.spider g (inner :: tail)) *
              (scale * B.triangle inner head next)) =
          scale ^ (next :: tail).length *
            (∑ inner : Fin q,
              B.spider g (inner :: tail) *
                B.triangle inner head next) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro inner _
            simp only [List.length_cons, pow_succ]
            ring
        _ = scale ^ (next :: tail).length *
            B.spider g (head :: next :: tail) := by
          rw [fuse B g tail head next]

/-- The scaled chain value of a list of colours in a basis pair. -/
def BasisPair.scaledChain (B : BasisPair K q)
    (scale : K) (g : Fin q → K) :
    List (Fin q) → K
  | [] =>
      ∑ colour : Fin q,
        ∑ r : Fin q, B.forward colour r * g r
  | head :: tail => B.scaledChainFrom scale g head tail

/-- A chain with `k` outer legs contains `k - 1` physical triangles
when `k > 0`. The degree-zero case contains none. -/
theorem scaledChain_eq_pow_spider
    (scale : K) (g : Fin q → K)
    (outer : List (Fin q)) :
    B.scaledChain scale g outer =
      scale ^ (outer.length - 1) * B.spider g outer := by
  cases outer with
  | nil =>
      simpa [BasisPair.scaledChain] using (isolated B g)
  | cons head tail =>
      simpa only [BasisPair.scaledChain, List.length_cons,
        Nat.add_sub_cancel_right] using
          scaledChainFrom_eq_pow_spider B scale g tail head

/-- Number of physical triangles used by column vertices of the
listed degrees. Degree-zero and degree-one vertices use none. -/
def triangleCount (degrees : List ℕ) : ℕ :=
  (degrees.map fun degree => degree - 1).sum

/-- The product of `scale^(degree - 1)` over the degrees is the scale to the triangle count. -/
theorem product_triangleScales
    (scale : K) (degrees : List ℕ) :
    (degrees.map fun degree => scale ^ (degree - 1)).prod =
      scale ^ triangleCount degrees := by
  induction degrees with
  | nil => simp [triangleCount]
  | cons degree degrees ih =>
      change scale ^ (degree - 1) *
          (degrees.map fun k => scale ^ (k - 1)).prod =
        scale ^ ((degree - 1) + triangleCount degrees)
      rw [ih, pow_add]

end SymPlGH.ProjectingSpider
