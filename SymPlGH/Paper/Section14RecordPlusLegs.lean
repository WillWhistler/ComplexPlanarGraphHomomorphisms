module

public import SymPlGH.Paper.Section14RecordTableInterface

/-!
# The items at the legs of the expressions of a record (Step 1 of Section 14.10)

The legs of a content stand at the items of a reading, each given by a node of the program (Step 1 (c)); a map of the
system has its legs at nodes of the program and at single displacement wires. We read the items of the source and of
the target of every node of the expressions of a record (`Record.exprLegs`): an item is a node of the program, read
forwards or as its dual (`Item.node`), or a single letter (`Item.wire`); the target of the map `φ_ψ` of a detached
tree is the string that leaves the tree (`RTree.items`). A placing of a cup, a rotation, a closing and a bending cut
the string of a node at a letter position, which is an item boundary (`splitItems`); a closing cuts the items after
that position again after the string of a node and its dual, which follows it, and closes the two.

`Record.WellTyped K r`: every node of the expressions has its items, and the words of its items are the source and the
target of its value (`nodeValue`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

/-- **An item at a leg**: a node of the program, read forwards (`dual = false`) or as its dual, or a single letter. -/
inductive Item
  | node (i : ℕ) (dual : Bool)
  | wire (a : Letter)
  deriving DecidableEq

namespace Item

/-- The word of an item. -/
def word (ws : WordProgram) : Item → Word
  | node i false => ws.word i
  | node i true => WordNode.dualWord (ws.word i)
  | wire a => [a]

/-- An item is a node of the program, or a single letter. -/
def InProgram (ws : WordProgram) : Item → Prop
  | node i _ => i < ws.length
  | wire _ => True

/-- The dual of an item. -/
def dual : Item → Item
  | node i b => node i (!b)
  | wire a => wire (a.1, !a.2)

end Item

/-- The word of a list of items. -/
def itemsWord (ws : WordProgram) (l : List Item) : Word := l.flatMap (Item.word ws)

/-- The dual of a list of items: reversed, every item dual. -/
def dualItems (l : List Item) : List Item := l.reverse.map Item.dual

/-- **The cut of a list of items after `n` letters**, when it falls on an item boundary. -/
def splitItems (ws : WordProgram) (n : ℕ) : List Item → Option (List Item × List Item)
  | [] => if n = 0 then some ([], []) else none
  | it :: l =>
      if n = 0 then some ([], it :: l)
      else if (it.word ws).length ≤ n then
        (splitItems ws (n - (it.word ws).length) l).map fun p => (it :: p.1, p.2)
      else none

/-- The items of the source and the target of a map `β` of a string that a kit gives, with the string of the node `p`
of the program first (`first = true`) or last, and single letters elsewhere: `β` goes from `W M` to `N W`, and `β⁻¹`
from `M W` to `W N`. -/
def kitItems (ws : WordProgram) (p : ℕ) (first : Bool) (w : Word) : List Item :=
  let L := (ws.word p).length
  if first then Item.node p false :: (w.drop L).map Item.wire
  else (w.take (w.length - L)).map Item.wire ++ [Item.node p false]

mutual
/-- **The items of the string that leaves a detached tree**, read round it from its root: a crossing by the string of
a node by the passage puts the dual of the node, the items of its subtree and the node, and by the inverse passage the
node, the items of its subtree and the dual of the node; a readout
leaf puts its node; a tree with a corner leaf is not detached. -/
def RTree.items : RTree → Option (List Item)
  | .equality cs => cs.items
  | .crossing _ p inv c => c.items.map fun l =>
      if inv then Item.node p false :: l ++ [Item.node p true] else Item.node p true :: l ++ [Item.node p false]
  | .readout _ _ p _ => some [Item.node p false]
  | .corner _ => none

/-- The items of the subtrees of a forest, in order. -/
def RForest.items : RForest → Option (List Item)
  | .nil => some []
  | .cons t rest => t.items.bind fun l => rest.items.map (l ++ ·)
end

/-- **The items of the source and the target of one node**, from those of the earlier nodes: `none` where a cut falls
inside an item, where a rotation is not of a content, where the closed letters are not the string of the node and its
dual, where the two words of a composition differ, or where the words of a rotated form do not join (the last
letters of the source of the left transport the dual of the first letters of the map, the two transports composed,
their target the dual of those letters followed by the source of the map). -/
def ENode.legs (K : RecordKit) (ws : WordProgram) (env : ℕ → Option (List Item × List Item)) :
    ENode → Option (List Item × List Item)
  | .fixed _ s g => some (s.map (Item.node · false), g.map (Item.node · false))
  | .cup p => some ([], [Item.node p false, Item.node p true])
  | .juxt a b => (env a).bind fun x => (env b).map fun y => (x.1 ++ y.1, x.2 ++ y.2)
  | .placeCup p a i => (env a).bind fun x =>
      (splitItems ws i x.2).map fun c => (x.1, c.1 ++ [Item.node p false, Item.node p true] ++ c.2)
  | .rotate a k => (env a).bind fun x =>
      if x.1 = [] then (splitItems ws k x.2).map fun c => (x.1, c.2 ++ c.1) else none
  | .close a i p => (env a).bind fun x => (splitItems ws i x.2).bind fun c =>
      (splitItems ws (2 * (ws.word p).length) c.2).bind fun d =>
        if itemsWord ws d.1 = ws.word p ++ WordNode.dualWord (ws.word p) then some (x.1, c.1 ++ d.2) else none
  | .apply m a => (env a).bind fun x => (env m).bind fun y =>
      if itemsWord ws x.2 = itemsWord ws y.1 then some (x.1, y.2) else none
  | .scalar _ a => env a
  | .fixedMap _ s g => some (s.map (Item.node · false), g.map (Item.node · false))
  | .transport p w inv =>
      let V := K.transport (ws.word p) w inv
      some (kitItems ws p (!inv) V.src, kitItems ws p inv V.tgt)
  | .detached t w => t.items.map fun l => ((K.detached t ws w).src.map Item.wire, dualItems l)
  | .mtensor a b => (env a).bind fun x => (env b).map fun y => (x.1 ++ y.1, x.2 ++ y.2)
  | .mcomp a b => (env a).bind fun x => (env b).bind fun y =>
      if itemsWord ws x.2 = itemsWord ws y.1 then some (x.1, y.2) else none
  | .bend a k => (env a).bind fun x => (splitItems ws k x.1).map fun c => (c.2, dualItems c.1 ++ x.2)
  | .ident p => some ([Item.node p false], [Item.node p false])
  | .rotMap tR tL j k => (env tR).bind fun xR => (env tL).bind fun xL => (env j).bind fun xJ =>
      (splitItems ws k xJ.2).bind fun cJ =>
        (splitItems ws ((itemsWord ws xR.1).length - k) xR.1).bind fun cR =>
          (splitItems ws ((itemsWord ws xL.1).length - k) xL.1).bind fun cL =>
            (splitItems ws k xL.2).bind fun cLt => (splitItems ws k xR.2).bind fun cRt =>
              if itemsWord ws cL.2 = WordNode.dualWord (itemsWord ws cJ.1) ∧
                  itemsWord ws cR.1 ++ itemsWord ws xL.2 = itemsWord ws xR.1 ++ itemsWord ws cLt.2 ∧
                  itemsWord ws xR.2 ++ itemsWord ws cLt.2 =
                    WordNode.dualWord (itemsWord ws cJ.1) ++ itemsWord ws xJ.1 ∧
                  itemsWord ws cR.2 = WordNode.dualWord (itemsWord ws cJ.1) ∧
                  itemsWord ws cLt.1 = WordNode.dualWord (itemsWord ws cJ.1) ∧
                  itemsWord ws cRt.1 = WordNode.dualWord (itemsWord ws cJ.1)
              then some (cR.1 ++ cL.1, cJ.2 ++ cJ.1) else none

/-- The items of all nodes of an expression list, written after those of an earlier prefix. -/
def legsFrom (K : RecordKit) (ws : WordProgram) :
    List (Option (List Item × List Item)) → List ENode → List (Option (List Item × List Item))
  | acc, [] => acc
  | acc, e :: rest => legsFrom K ws (acc ++ [e.legs K ws fun j => acc.getD j none]) rest

/-- **The items of the source and of the target of the node at an address** of the expressions of a record. -/
def Record.exprLegs (K : RecordKit) (r : Record) (i : ℕ) : Option (List Item × List Item) :=
  (legsFrom K r.program [] r.exprs).getD i none

/-- **A well-typed record** (Step 1 (c)): every node of its expressions has its items, which are nodes of the program
or single letters, and the words of the items are the source and the target of its value. -/
def Record.WellTyped (K : RecordKit) (r : Record) : Prop :=
  ∀ i < r.exprs.length, ∃ src tgt, r.exprLegs K i = some (src, tgt) ∧
    itemsWord r.program src = (nodeValue K r i).src ∧ itemsWord r.program tgt = (nodeValue K r i).tgt ∧
      ∀ it ∈ src ++ tgt, it.InProgram r.program

end SymPlGH.Paper.Section14Record
