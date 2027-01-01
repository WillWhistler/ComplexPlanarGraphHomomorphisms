module

public import SymPlGH.Assembly.Sheet
public import SymPlGH.Problem.Binary.BinaryFiniteType

/-!
# The Normal form lemma: statement

For a matrix of finite type, every unary and binary gadget value is flat
(its nonzero entries have pairwise torsion ratios). The Normal form lemma
reads the shape of a support component off the flatness of explicit binary
gadget values: the single edge and the paths of two bundles of parallel
edges. A support component with at least two colours is then a complete
looped block or a complete bipartite block, and its block is, up to one
nonzero scalar, a periodic lift (Section 2): an
`OrdinaryLift` for a looped block, a `PeriodicLift` of the rectangular block
for a bipartite one.

The statement is over the complex numbers and does not refer to plane
graphs; the gadget values are written out as matrices.
-/

@[expose] public section

namespace SymPlGH.Paper.FiniteType

open SymPlGH SymPlGH.Assembly

/-- The value of the two-mark gadget made of a bundle of `a` parallel edges
from the first mark to one internal vertex and a bundle of `b` parallel
edges from it to the second mark. -/
def pathValue {n : Type*} [Fintype n] (M : Matrix n n ℂ) (a b : ℕ) : Matrix n n ℂ :=
  Matrix.of fun x y => ∑ v, M x v ^ a * M v y ^ b

/-- A matrix is flat when all ratios of its nonzero entries are roots of
unity. -/
def Flat {n : Type*} (A : Matrix n n ℂ) : Prop :=
  HasTorsionRatios fun p : n × n => A p.1 p.2

/-- The support graph of a matrix: distinct colours are adjacent when the
entry between them is nonzero. -/
def supportGraph {n : Type*} (M : Matrix n n ℂ) : SimpleGraph n :=
  SimpleGraph.fromRel fun i j => M i j ≠ 0

/-- **Normal form lemma.** Let `M` be a symmetric complex matrix on at least
two colours whose support graph is connected. If `M` is flat and every
path of two bundles of parallel edges has a flat value, then either

* `M` is zero-free and is an ordinary periodic lift (a complete looped
  block), or
* `M` has complete bipartite support with shores `side`, and the
  rectangular block is a periodic lift for every numbering of the two
  shores. -/
def NormalFormLemma : Prop :=
  ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ), M.IsSymm → 2 ≤ k → (supportGraph M).Connected →
    Flat M → (∀ a b : ℕ, 0 < a → 0 < b → Flat (pathValue M a b)) →
      ((∀ i j, M i j ≠ 0) ∧ Nonempty (OrdinaryLift fun i j => M i j)) ∨
      ∃ side : Fin k → Bool, (∀ i j, M i j = 0 ↔ side i = side j) ∧
        ∀ {l r : ℕ} (eL : Fin l ≃ {i // side i = false}) (eR : Fin r ≃ {i // side i = true}),
          Nonempty (PeriodicLift fun x y => M (eL x) (eR y))

end SymPlGH.Paper.FiniteType
