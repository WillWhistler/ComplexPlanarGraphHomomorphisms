module

public import SymPlGH.Core.Finite.FiniteGroupTreeChargeWord
public import Mathlib.Data.Vector.Basic
public import Batteries.Data.Fin.Lemmas
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Nodup

/-!
# Indexed simultaneous recovery of symbolic tree-charge words

An index table may contain several darts for the same tree vertex.
One simultaneous round substitutes the current child words in
reverse child order and appends the vertex letter. After enough
rank-decreasing rounds, the table agrees with the recursively
defined charge words at every canonical vertex index.
-/

@[expose] public section

namespace SymPlGH.Core

variable {V : Type} [DecidableEq V]

namespace RankedRootedTree

/-- One simultaneous symbolic-word table step. -/
def indexedChargeWordTableStep {n : ℕ}
    (tree : RankedRootedTree V)
    (children : V → List V)
    (index : V → Fin n) (decode : Fin n → V)
    (table : Vector (List V) n) : Vector (List V) n :=
  Vector.ofFn fun i =>
    let vertex := decode i
    if vertex = tree.root then [] else
      ((children vertex).reverse.flatMap fun child =>
        table.get (index child)) ++ [vertex]

/-- After one indexed charge word table step, the root entry is empty and every other entry is the
    concatenation of the children words in reverse order followed by the vertex itself. -/
@[simp] theorem indexedChargeWordTableStep_get {n : ℕ}
    (tree : RankedRootedTree V)
    (children : V → List V)
    (index : V → Fin n) (decode : Fin n → V)
    (table : Vector (List V) n) (i : Fin n) :
    (tree.indexedChargeWordTableStep children index decode
      table).get i =
      if decode i = tree.root then [] else
        ((children (decode i)).reverse.flatMap fun child =>
          table.get (index child)) ++ [decode i] := by
  simp [indexedChargeWordTableStep]

end RankedRootedTree

end SymPlGH.Core
