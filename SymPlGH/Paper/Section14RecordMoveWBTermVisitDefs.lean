module

public import SymPlGH.Paper.Section14RecordFormsRotate
public import SymPlGH.Paper.Section14RecordMoveWBTermTrees
public import SymPlGH.Paper.Section14RecordMoveWBStagesCups
public import SymPlGH.Paper.Section14OpenUnmarkedGhosts
public import SymPlGH.Paper.Section14RecordDartCodeLinv

/-!
# The unshaded bigon on records: the string carried across the face `F₁` (Theorem 14.10, `The diagram`)

After the vacuum step the string `T` of the deleted corner of `b` crosses the leg of that corner as one crossing
`κQ` by the node `PQ` of the program. In the last line of the proof of Theorem 14.10 the string is carried across the
part `P_x Y` of the face `F₁`: it crosses the leg of each corner of that part and each hanging tree there, and the
consecutive crossings are joined through the unshaded faces along that part by cups of `T`. On the record:

* the crossing `κQ` leaves the leg of the deleted corner (`RTree.dropKey`);
* the face `F₁` is walked from the dart across the edge of the root corner (`WBVisitKeys.host`); along each edge,
  each hanging tree of its stretch gets a crossing by `PQ` at its root, and the corner at the end of the edge, except
  the deleted one, gets a crossing on its leg by the dual string (`RTree.visitLeaves`), or above the root of its tree
  when it is the root corner of its vertex;
* the readings of the faces read the new sides: along an edge of `F₁` the stretch items of the new hanging trees, in
  each sector the entering side of the visit of the corner before it, the old items without those of `κQ`, and the
  leaving side of the visit of the corner after it (`WBVisitKeys.entry`);
* the cups between consecutive visits lie in the face across the edge of the later one (`WBVisitKeys.faceCups`).

Each new crossing has its own key: `b + x` for the corner at the dart `x`, `b + count·(j+1) + e` for the `j`-th
hanging tree of the edge of `e`, with `b` above every key of the record.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- The period of `f` at `x`, searched within `n` steps (`n` when not found). -/
def cyclePeriod (f : ℕ → ℕ) (x n : ℕ) : ℕ :=
  (((List.range n).find? fun k => f^[k + 1] x == x).map (· + 1)).getD n

/-- **The cycle of `f` through `x`**, listed from `x`. -/
def cycleFrom (f : ℕ → ℕ) (x n : ℕ) : List ℕ := (List.range (cyclePeriod f x n)).map fun k => f^[k] x

/-! ## Trees -/

mutual
/-- **The crossing with the key `κ` removed** from a tree: its child stands in its place. -/
def RTree.dropKey (κ : ℕ) : RTree → RTree
  | .equality cs => .equality (RForest.dropKey κ cs)
  | .crossing key p inv c => if key = κ then RTree.dropKey κ c else .crossing key p inv (RTree.dropKey κ c)
  | .readout key k p dd => .readout key k p dd
  | .corner c => .corner c

/-- The crossing with the key `κ` removed from a forest. -/
def RForest.dropKey (κ : ℕ) : RForest → RForest
  | .nil => .nil
  | .cons t rest => .cons (RTree.dropKey κ t) (RForest.dropKey κ rest)
end

mutual
/-- **Crossings on the legs of the visited corners**: a corner leaf `c` with a key `g c` gets the crossing with that
key by the dual of the string of the node `P` (the inverse passage). -/
def RTree.visitLeaves (g : ℕ → Option ℕ) (P : ℕ) : RTree → RTree
  | .equality cs => .equality (RForest.visitLeaves g P cs)
  | .crossing key p inv c => .crossing key p inv (RTree.visitLeaves g P c)
  | .readout key k p dd => .readout key k p dd
  | .corner c =>
    match g c with
    | some κ => .crossing κ P true (.corner c)
    | none => .corner c

/-- Crossings on the legs of the visited corners of a forest. -/
def RForest.visitLeaves (g : ℕ → Option ℕ) (P : ℕ) : RForest → RForest
  | .nil => .nil
  | .cons t rest => .cons (RTree.visitLeaves g P t) (RForest.visitLeaves g P rest)
end

/-- **A tree that is an empty equality tensor under crossings**: its diagram is a ghost. -/
def RTree.isGhostR : RTree → Bool
  | .equality .nil => true
  | .crossing _ _ _ c => RTree.isGhostR c
  | _ => false

/-! ## The data of the visit -/

/-- **The data of the visit on a record**: the dart `i` of the bigon on the shore `L` (the root corner of its vertex,
the first corner visited), the key `kQ` and the node `PQ` of the crossing on the leg of the deleted corner of `b`,
and the base `b` of the new keys. -/
structure WBVisitKeys where
  i : ℕ
  kQ : ℕ
  PQ : ℕ
  b : ℕ

/-- **A visit**: of the corner at a dart, or of the `j`-th hanging tree on the edge of a dart. -/
inductive Visit
  | corner (x : ℕ)
  | fringe (e j : ℕ)

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- The deleted corner of `b`: `left⁻¹ (right i)`. -/
def kb : ℕ := r.graph.Linv (r.graph.R V.i)

/-- **The face `F₁` of the walk**, listed from the dart across the edge of the root corner. -/
def host : List ℕ := cycleFrom r.graph.F (r.graph.R V.i) r.graph.count

/-- **The corner at the dart `x` is a ghost root**: the root corner of a vertex whose tree is an empty equality
tensor under crossings (its strip is removed with the ghosts). -/
def ghostRoot (x : ℕ) : Bool := r.vertexTrees.any fun v => v.1 == x && v.2.isGhostR

/-- **The corner at the dart `x` is visited**: its edge before it is an edge of `F₁`, it is not the deleted
corner, and it is not a ghost root. -/
def visited (x : ℕ) : Bool := decide (r.graph.L x ∈ V.host r) && decide (x ≠ V.kb r) && !ghostRoot r x

/-- The dart `x` is the root dart of a vertex tree. -/
def isRoot (x : ℕ) : Bool := r.vertexTrees.any fun v => v.1 == x

/-- The hanging trees of the stretch on the edge of the dart `e`. -/
def stretch (e : ℕ) : List (Bool × RTree) := (r.stretches.lookup e).getD []

/-- The key of the visit of the corner at the dart `x`. -/
def cornerKey (x : ℕ) : ℕ := V.b + x

/-- The key of the visit of the `j`-th hanging tree on the edge of the dart `e`. -/
def fringeKey (e j : ℕ) : ℕ := V.b + r.graph.count * (j + 1) + e

/-- **The entering side of the visit of a corner**: the far side of its crossing on the leg (the near side of the
crossing above the root, for a root corner). -/
def enterItem (x : ℕ) : RItem := ⟨V.cornerKey x, some (!isRoot r x), V.PQ⟩

/-- **The leaving side of the visit of a corner.** -/
def leaveItem (x : ℕ) : RItem := ⟨V.cornerKey x, some (isRoot r x), V.PQ⟩

/-- The key of the crossing on the leg of the corner leaf named `c`, when that corner is visited and not a root. -/
def leafKey (c : ℕ) : Option ℕ :=
  ((List.range r.graph.count).find? fun x => V.visited r x && !isRoot r x && r.graph.cornerNames.getD x 0 == c).map
    V.cornerKey

/-- **A vertex tree after the visit**: the crossing `κQ` removed, the crossings on the legs of the visited corners,
and the crossing above the root when the root corner is visited. -/
def vertexTree (v : ℕ × RTree) : ℕ × RTree :=
  (v.1, if V.visited r v.1 then .crossing (V.cornerKey v.1) V.PQ false
      (RTree.visitLeaves (V.leafKey r) V.PQ (RTree.dropKey V.kQ v.2))
    else RTree.visitLeaves (V.leafKey r) V.PQ (RTree.dropKey V.kQ v.2))

/-- **A stretch after the visit**: on an edge of `F₁` each hanging tree gets a crossing at its root. -/
def stretchAfter (s : ℕ × List (Bool × RTree)) : ℕ × List (Bool × RTree) :=
  if s.1 ∈ V.host r then (s.1, s.2.mapIdx fun j t => (t.1, .crossing (V.fringeKey r s.1 j) V.PQ false t.2)) else s

/-- **The items of the stretch on the edge of `e` after the visit.** -/
def stretchItemsAfter (e : ℕ) : List RItem :=
  if e ∈ V.host r then
    ((stretch r e).mapIdx fun j t =>
      (⟨V.fringeKey r e j, some false, V.PQ⟩ :: (t.2.ritems ++ [⟨V.fringeKey r e j, some true, V.PQ⟩]))).flatten
  else r.stretchItems e

/-- The entering side read at the start of the sector at the dart `u`: of the visit of the corner `left u`. -/
def sectorX (u : ℕ) : List RItem := if V.visited r (r.graph.L u) then [V.enterItem r (r.graph.L u)] else []

/-- The leaving side read at the end of the sector at the dart `u`: of the visit of the corner `left⁻¹ u`. -/
def sectorY (u : ℕ) : List RItem := if V.visited r (r.graph.Linv u) then [V.leaveItem r (r.graph.Linv u)] else []

/-- **The items of a dart `w` of a face after the visit**, with the dart `w'` before it: the stretch items of the
edge of `w` after the visit, then the sector at `right w'`: the entering side, the old items without those of
`κQ`, the leaving side. -/
def entry (w w' : ℕ) (its : List RItem) : List RItem :=
  V.stretchItemsAfter r (r.graph.R w) ++ V.sectorX r (r.graph.R w') ++
    (its.drop (r.stretchItems (r.graph.R w)).length).filter (fun it => it.key != V.kQ) ++ V.sectorY r (r.graph.R w')

/-- **A face after the visit**: its darts, the items of each dart after the visit, and its content. -/
def faceAfter (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
  (f.1, ((f.1.zip (f.1.rotate (f.1.length - 1))).zip f.2.1).map (fun a => V.entry r a.1.1 a.1.2 a.2), f.2.2)

/-! ## The visits and the cups -/

/-- The entering side of a visit. -/
def enterOf : Visit → RItem
  | .corner x => V.enterItem r x
  | .fringe e j => ⟨V.fringeKey r e j, some false, V.PQ⟩

/-- The leaving side of a visit. -/
def leaveOf : Visit → RItem
  | .corner x => V.leaveItem r x
  | .fringe e j => ⟨V.fringeKey r e j, some true, V.PQ⟩

/-- The visits of the hanging trees on the edge of `e`, in order. -/
def fringeVisits (e : ℕ) : List Visit := (List.range (stretch r e).length).map (Visit.fringe e)

/-- **The visits in host order, each with its edge**: along each edge `e` of `F₁` its hanging trees, then the
corner at its end when it is visited, all with the edge `e`. -/
def visitTagged : List (ℕ × Visit) :=
  (V.host r).flatMap fun e =>
    (fringeVisits r e ++ (if V.visited r (r.graph.R e) then [Visit.corner (r.graph.R e)] else [])).map (e, ·)

/-- **The visits in host order.** -/
def visitList : List Visit := (V.visitTagged r).map Prod.snd

/-- The cups of a run of tagged visits: the leaving side of each with the entering side of the next, with the edge
of the next. -/
def tagCups : List (ℕ × Visit) → List (ℕ × (RItem × RItem))
  | [] => []
  | [_] => []
  | a :: b :: l => (b.1, (V.leaveOf r a.2, V.enterOf r b.2)) :: tagCups (b :: l)

/-- **The cups of a face** after the visit: those between consecutive visits whose later visit lies on an edge of
`F₁` across which the face lies. -/
def faceCups (f : List ℕ × List (List RItem) × ℕ) : List (RItem × RItem) :=
  ((V.tagCups r (V.visitTagged r)).filter fun c => f.1.any fun w => r.graph.R w == c.1).map Prod.snd

end WBVisitKeys

end SymPlGH.Paper.Section14Record
