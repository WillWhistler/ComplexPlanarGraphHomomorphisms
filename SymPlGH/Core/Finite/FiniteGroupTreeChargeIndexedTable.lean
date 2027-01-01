module

public import SymPlGH.Core.Finite.FiniteGroupTreeChargeTriangular
/-!
# Indexed table inversion of ordered tree charges

A finite index table may contain several slots for one tree vertex.
An index and decoder with `decode (index v) = v` suffice to recover
the ordered charge inverse in a bounded number of simultaneous rounds.
This form uses the dart-number table of a physical map without
renumbering its vertex identifiers.
-/

@[expose] public section

namespace SymPlGH.Core

variable {V G : Type} [DecidableEq V] [Group G]

namespace RankedRootedTree

/-- One simultaneous update in a supplied finite index table. -/
def indexedChargeTableStep {n : ℕ}
    (tree : RankedRootedTree V)
    (children : V → List V)
    (charge : tree.RootFixed (G := G))
    (index : V → Fin n) (decode : Fin n → V)
    (table : Vector G n) : Vector G n :=
  Vector.ofFn fun i =>
    let v := decode i
    if v = tree.root then 1
    else (((children v).map fun child =>
      (table.get (index child))⁻¹).prod)⁻¹ * charge.1 v

/-- Start with all labels equal to one and run simultaneous updates. -/
def indexedChargeTableSweep {n : ℕ}
    (tree : RankedRootedTree V)
    (children : V → List V)
    (charge : tree.RootFixed (G := G))
    (index : V → Fin n) (decode : Fin n → V)
    (rounds : ℕ) : Vector G n :=
  ((tree.indexedChargeTableStep children charge index decode)^[rounds])
    (Vector.replicate n 1)

/-- After one indexed charge table step, the root entry is one and every other entry is the inverse
    of the product of the inverse children entries times the charge of that vertex. -/
@[simp] theorem indexedChargeTableStep_get {n : ℕ}
    (tree : RankedRootedTree V)
    (children : V → List V)
    (charge : tree.RootFixed (G := G))
    (index : V → Fin n) (decode : Fin n → V)
    (table : Vector G n) (i : Fin n) :
    (tree.indexedChargeTableStep children charge index decode
      table).get i =
      if decode i = tree.root then 1
      else (((children (decode i)).map fun child =>
        (table.get (index child))⁻¹).prod)⁻¹ *
          charge.1 (decode i) := by
  simp [indexedChargeTableStep]

/-- Before any rounds every entry is one. -/
@[simp] theorem indexedChargeTableSweep_zero_get {n : ℕ}
    (tree : RankedRootedTree V)
    (children : V → List V)
    (charge : tree.RootFixed (G := G))
    (index : V → Fin n) (decode : Fin n → V)
    (i : Fin n) :
    (tree.indexedChargeTableSweep children charge index decode
      0).get i = 1 := by
  simp [indexedChargeTableSweep]

end RankedRootedTree

end SymPlGH.Core
