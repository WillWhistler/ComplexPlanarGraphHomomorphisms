module

public import Mathlib.Data.List.NodupEquivFin
public import SymPlGH.Statement.ExplicitFiniteGraphCode
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Perm
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.TypeStar

/-!
Row-major enumeration of a dependent family of finite fibres: the explicit list of rows, its
membership, duplicate-freeness and length, and the induced numbering equivalence.
-/

@[expose] public section

namespace PlanarCounting.Statement

/-- The row-major list of all pairs of a row and a position in its fibre. -/
def finFibreRows {R : ℕ} (sizes : Fin R → ℕ) :
    List (Σ r : Fin R, Fin (sizes r)) :=
  (List.ofFn (fun r : Fin R =>
    List.ofFn (fun t : Fin (sizes r) => Sigma.mk r t))).flatten

/-- The fibre rows have the total size. -/
@[simp] theorem finFibreRows_length {R : ℕ}
    (sizes : Fin R → ℕ) :
    (finFibreRows sizes).length = ∑ r : Fin R, sizes r := by
  simp [finFibreRows, List.length_flatten, List.sum_ofFn]

end PlanarCounting.Statement
