module

public import SymPlGH.Paper.Section14RecordMoveWBPieces

/-!
# A crossing by the inverse passage read by the passage (proof of Theorem 14.10, `Clearing`)

A crossing `κ` by the inverse passage on the node `p` is the same strip as a crossing by the passage on a node `p'`
for the dual of the string of `p`: the same word, the same legs (`RTree.flipKey`). The items of the crossing then name
`p'` (`renameItem`). `Record.flipCrossing` writes the node `.dual p` and re-expresses the crossing so; `Record.flipStem`
does it for the crossing on the stem of the vertex at a root, when it is by the inverse passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

mutual
/-- **The crossing with the key `κ` read by the passage on the node `p'`.** -/
def RTree.flipKey (κ p' : ℕ) : RTree → RTree
  | .equality cs => .equality (cs.flipKey κ p')
  | .crossing k p inv c =>
    if k = κ then .crossing k p' false (c.flipKey κ p') else .crossing k p inv (c.flipKey κ p')
  | .readout key k p d => .readout key k p d
  | .corner c => .corner c

/-- The crossing with the key `κ` of a forest read by the passage on the node `p'`. -/
def RForest.flipKey (κ p' : ℕ) : RForest → RForest
  | .nil => .nil
  | .cons t rest => .cons (t.flipKey κ p') (rest.flipKey κ p')
end

/-- An item of a side of the crossing with the key `κ` names the node `p'`. -/
def renameItem (κ p' : ℕ) (it : RItem) : RItem :=
  if it.key = κ ∧ it.side.isSome then { it with node := p' } else it

namespace Record

/-- **The trees and the items of a record with the crossing `κ` read on the node `p'`.** -/
def renameKey (r : Record) (κ p' : ℕ) : Record :=
  { r with
    vertexTrees := r.vertexTrees.map fun v => (v.1, v.2.flipKey κ p')
    stretches := r.stretches.map fun s => (s.1, s.2.map fun t => (t.1, t.2.flipKey κ p'))
    faces := r.faces.map fun f => (f.1, f.2.1.map (List.map (renameItem κ p')), f.2.2) }

/-- **The crossing `κ` on the node `p`, by the inverse passage, read by the passage** on a new node for the dual of
the string of `p`. -/
def flipCrossing (r : Record) (κ p : ℕ) : Record :=
  ({ r with program := r.program ++ [.dual p] } : Record).renameKey κ r.program.length

/-- The tree on the stem of the vertex at the root `j`: the tree at the root, or the first subtree of the equality
tensor at the root. -/
def stemAt (r : Record) (j : ℕ) : RTree :=
  match r.wbTreeAt j with
  | .equality (.cons T _) => T
  | T => T

/-- The key and the node of the crossing on the stem at the root `j`, when it is by the inverse passage. -/
def stemInv (r : Record) (j : ℕ) : Option (ℕ × ℕ) :=
  match r.stemAt j with
  | .crossing κ p true _ => some (κ, p)
  | _ => none

/-- **The crossing on the stem at the root `j` read by the passage**, when it is by the inverse passage. -/
def flipStem (r : Record) (j : ℕ) : Record :=
  match r.stemInv j with
  | some x => r.flipCrossing x.1 x.2
  | none => r

end Record

end SymPlGH.Paper.Section14Record
