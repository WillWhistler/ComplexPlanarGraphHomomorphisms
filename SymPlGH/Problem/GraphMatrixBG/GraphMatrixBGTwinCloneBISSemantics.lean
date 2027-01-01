module

public import SymPlGH.Problem.Bipartite.BipartiteIndependentSetSource
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Basic
/-!
# Restricted-template twin-clone semantics for bipartite independent sets

A colour is in `D′`, `B`, or `E`, with cardinalities `a`, `b`, `c`.
The directed restricted relation forbids only `B × D′`. Replace each
left vertex by `s` twins and each right vertex by `t` twins, and each
source edge by every directed pair of its twins. A left vertex is
selected when at least one twin has colour `B`; a right vertex is
selected when at least one twin has colour `D′`. The relation holds
exactly when these masks form a bipartite independent set.

For one left vertex the unselected and selected multiplicities are
`(a+c)^s` and `(a+b+c)^s-(a+c)^s`. The right multiplicities are
`(b+c)^t` and `(a+b+c)^t-(b+c)^t`. Thus the clone count is the
bivariate independent-set generating sum with those four weights.
Explicit shore counts pay for isolates; the edge list retains repeats.
-/

@[expose] public section

open scoped Classical BigOperators

namespace SymPlGH.Problem.GraphMatrix.BGTwinClone
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

/-- The left mask of an assignment. -/
def maskL (f : α → Bool) (assignment : ι → α) : ι → Bool := fun i => f (assignment i)
/-- The right mask of an assignment. -/
def maskR (f : β → Bool) (assignment : κ → β) : κ → Bool := fun i => f (assignment i)

end SymPlGH.Problem.GraphMatrix.BGTwinClone


namespace SymPlGH.Problem.GraphMatrix.BGTwinClone
/-- The colours of the template: three blocks of sizes `a`, `b`, `c`. -/
abbrev Colour (a b c : ℕ) := Fin a ⊕ (Fin b ⊕ Fin c)

/-- The colour lies in the `b` block. -/
def isB {a b c : ℕ} : Colour a b c → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr _) => false

/-- The colour lies in the `a` block. -/
def isD {a b c : ℕ} : Colour a b c → Bool
  | .inl _ => true
  | .inr _ => false

/-- Some slot has a colour in the `b` block. -/
def leftSelected {a b c s : ℕ} (slot : Fin s → Colour a b c) : Bool :=
  decide (∃ q, isB (slot q) = true)

/-- Some slot has a colour in the `a` block. -/
def rightSelected {a b c t : ℕ} (slot : Fin t → Colour a b c) : Bool :=
  decide (∃ q, isD (slot q) = true)

end SymPlGH.Problem.GraphMatrix.BGTwinClone
namespace SymPlGH.Problem.GraphMatrix.BGTwinClone

end SymPlGH.Problem.GraphMatrix.BGTwinClone
namespace SymPlGH.Problem.GraphMatrix.BGTwinClone

end SymPlGH.Problem.GraphMatrix.BGTwinClone

namespace SymPlGH.Problem.GraphMatrix.BGTwinClone

end SymPlGH.Problem.GraphMatrix.BGTwinClone
