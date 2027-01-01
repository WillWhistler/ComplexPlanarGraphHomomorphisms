module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvTrees
public import SymPlGH.Paper.Section14RecordMoveWLPCounts

/-!
# The unshaded bigon on records: the place of the visit (Theorem 14.10, `The diagram`)

The facts of the record before the visit that the invariants after it rest on (`VisitSpot`): the dart code is read
from a map, the face `F₁` lists distinct darts and holds at most half of them (it is shaded, and the pairing changes
the colour), the string `PQ` of the crossing `κQ` is a node of the program and `κQ` is a crossing by the passage, the
base `b` of the new keys lies above every key, the roots of the vertex trees are distinct darts and the names of
their corner leaves are distinct, the visited corners
other than roots have distinct names that are corner leaves of the vertex trees, the tree of a visited root has a
leaf; for each face, the new reading, read from its last item when a cup wraps, is the old reading rotated once the
items of the cups are left out and the two sides of `κQ` named back (`WBVisitKeys.unrename`), and its items are single
items and the two sides of cups side by side (`CupBlocks`); and the rotations of the contents number at most one for
each dart and one more (`WBVisitKeys.faceRots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **A reading made of single items and cups**: each item is not a side of a cup of `C`, or it is the first side of a
cup of `C` followed at once by the second side of that cup. -/
inductive CupBlocks (C : List (RItem × RItem)) : List RItem → Prop
  | nil : CupBlocks C []
  | one (a : RItem) (rest : List RItem) : WBVisitKeys.inCups C a = false → CupBlocks C rest → CupBlocks C (a :: rest)
  | cup (a b : RItem) (rest : List RItem) (c : RItem × RItem) : c ∈ C → a.ks = c.1.ks → b.ks = c.2.ks →
      CupBlocks C rest → CupBlocks C (a :: b :: rest)

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- The face `fi` of the record before the visit (the empty face beyond the list). -/
def faceAt (fi : ℕ) : List ℕ × List (List RItem) × ℕ := r.faces.getD fi ([], [], 0)

/-- **The rotations of the content of the face `fi`** in the visit: the items of the shift, and one more when a cup
wraps. -/
def faceRots (fi : ℕ) : ℕ :=
  V.shift r (V.faceCups r (faceAt r fi)) (Record.faceReading (faceAt r fi))
      (Record.faceReading (V.faceAfter r (faceAt r fi))) +
    if wraps (V.faceCups r (faceAt r fi)) (Record.faceReading (V.faceAfter r (faceAt r fi))) then 1 else 0

/-- **The reading of a face in the visit**: the new reading `N`, read from its last item when a cup wraps, without the
items of the cups and with the two sides of `κQ` named back, is the old reading `O` rotated by the shift; and it is
made of single items and cups. -/
def ReadingSpot (fi : ℕ) : Prop :=
  ((startReading (V.faceCups r (faceAt r fi)) (Record.faceReading (V.faceAfter r (faceAt r fi)))).filter
      (fun it => !inCups (V.faceCups r (faceAt r fi)) it)).map (V.unrename r) =
    (Record.faceReading (faceAt r fi)).rotate
      (V.shift r (V.faceCups r (faceAt r fi)) (Record.faceReading (faceAt r fi))
        (Record.faceReading (V.faceAfter r (faceAt r fi)))) ∧
  CupBlocks (V.faceCups r (faceAt r fi))
    (startReading (V.faceCups r (faceAt r fi)) (Record.faceReading (V.faceAfter r (faceAt r fi))))

end WBVisitKeys

/-- **The place of the visit on a record** (proof of Theorem 14.10, `The diagram`): the facts of the record before
the visit that the invariants after it rest on. -/
structure VisitSpot (r : Record) (V : WBVisitKeys) : Prop where
  code : r.graph.FromMap
  host_lt : ∀ e ∈ V.host r, e < r.graph.count
  host_nodup : (V.host r).Nodup
  host_half : 2 * (V.host r).length ≤ r.graph.count
  PQ_lt : V.PQ < r.program.length
  kQ_inv : (r.rtrees.map (RTree.invOf V.kQ)).reduceOption.headD false = false
  b_fresh : ∀ κ ∈ r.rtrees.flatMap RTree.keys, κ < V.b
  roots_lt : ∀ v ∈ r.vertexTrees, v.1 < r.graph.count
  roots_nodup : (r.vertexTrees.map Prod.fst).Nodup
  names_nodup : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).Nodup
  names_inj : ∀ x < r.graph.count, ∀ y < r.graph.count, V.visited r x = true → V.visited r y = true →
    WBVisitKeys.isRoot r x = false → WBVisitKeys.isRoot r y = false →
    r.graph.cornerNames.getD x 0 = r.graph.cornerNames.getD y 0 → x = y
  leaf_visited : ∀ x < r.graph.count, V.visited r x = true → WBVisitKeys.isRoot r x = false →
    r.graph.cornerNames.getD x 0 ∈ (r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames
  root_leaves : ∀ v ∈ r.vertexTrees, V.visited r v.1 = true → 0 < v.2.leaves
  reading : ∀ fi < r.faces.length, V.ReadingSpot r fi
  rots : ((List.range r.faces.length).map (V.faceRots r)).sum ≤
    r.graph.count + 1 + (2 * r.treeCrossings + r.treeReadouts)

end SymPlGH.Paper.Section14Record
