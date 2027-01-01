module

public import SymPlGH.Paper.Section14RecordDarts
public import SymPlGH.Paper.Section14RecordProgramBits
public import SymPlGH.Paper.Section14RecordPlusLegs
public import SymPlGH.Paper.Section14OpenUnmarked
public import SymPlGH.Paper.Section14RecordMoveCleanTransfer

/-!
# One move on a record, the detached trees, and the run (Lemma 14.23): statements

The run of Lemma 14.23 is a fold of steps over the records. This file states what one step provides and what the
fold needs.

* `RunInv`: the syntactic invariants that every record of the run keeps. These are the program referring backwards,
  the trees in normal form with their absorbed readouts fitting their strings, the keyed items, the typed
  expressions, and the expressions referring to the program.
* `Holds`: a record is a record of the run of an instance at exponent `q`. It keeps `RunInv` and the depths of
  its readout leaves (`Record.ReadoutDepths`), it describes an unmarked open state with the invariant, and
  `Z_W(G,w) = n^q` times the value of that state.
* `MoveKind` and `Applies`: the five configurations of Lemma 14.5 with their moves (Lemmas 14.8, 14.9(a), 14.9(b),
  Theorem 14.10, Lemma 14.11; the separating bigon does not occur without protected vertices), read on the dart code
  of the record.
* `MoveSpec`: a move on records, with its replacement of the detached trees (Lemma 14.22). It maps a record that
  holds, at a dart where its configuration applies, to the value `0` or to a record that holds at exponent
  `q - δ`, with four darts fewer. It increases the program by at most `83|G| + 32` nodes and the expressions by at
  most `7(36|G| + 20)`, adds at most one readout leaf, and keeps the corner leaves at half the darts.
* `DetachedSpec` (Lemma 14.22 on records): a closed tree is tested for the value `0`, and otherwise replaced by the
  box of a displacement wire, with the same value.
* `SelectionSpec` (Lemma 14.5 on records): a record that holds and has an edge has a dart at which some move applies.
* `StepPrograms`: polynomial-time programs for the selection (returning a move and a dart where it applies, or
  nothing when no move applies) and for each move, on the bit encoding of records.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14OpenUnmarked
open scoped BigOperators

/-- The value of an unmarked open state (the colours of the marks are not read). -/
def uvalue (Kt : OpenKit) {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) : ℂ := st.value Kt 0 0

/-! ## The invariants of the run -/

/-- Every readout leaf of a tree has absorbed strings that fit its string (`Fits`). -/
def RTree.ReadoutsFit (ws : WordProgram) : RTree → Prop
  | .equality cs => RForest.ReadoutsFit ws cs
  | .crossing _ _ _ c => RTree.ReadoutsFit ws c
  | .readout _ _ p d => Fits (peel ws p d).1 (ws.word p).length
  | .corner _ => True
where
  /-- Every readout leaf of a forest fits. -/
  RForest.ReadoutsFit (ws : WordProgram) : RForest → Prop
  | .nil => True
  | .cons t rest => RTree.ReadoutsFit ws t ∧ RForest.ReadoutsFit ws rest

/-- The node that an application applies, as a map (`apply m a` refers to `m` as its map). -/
def ENode.mapRefs : ENode → List ℕ
  | .apply m _ => [m]
  | _ => []

/-- The nodes that a node refers to as arguments: all its references but the map of an application. -/
def ENode.argRefs : ENode → List ℕ
  | .apply _ a => [a]
  | e => e.refs

/-- **Every node of the expressions is referred to at most once in all** (the form of the linearity before applied
forms; `Record.ExprsLinear.of_refs`). -/
def Record.RefsLinear (r : Record) : Prop := ∀ j, (r.exprs.flatMap ENode.refs).count j ≤ 1

/-- **Every node of the expressions is referred to at most once as an argument, and at most once as the map of an
application.** -/
def Record.ExprsLinear (r : Record) : Prop :=
  ∀ j, (r.exprs.flatMap ENode.argRefs).count j ≤ 1 ∧ (r.exprs.flatMap ENode.mapRefs).count j ≤ 1

/-- **The nodes below the contents and below the maps of the forms are visited once each**: no node lies twice below
the contents of the faces, nor twice below the maps of the forms, and nothing below the content of a face lies below
the map of a form of another node. -/
def Record.BelowSep (r : Record) : Prop :=
  ((r.faces.map fun f => f.2.2).flatMap (r.below (r.exprs.length + 1))).Nodup ∧
  ((r.forms.map BVForm.map).flatMap (r.below (r.exprs.length + 1))).Nodup ∧
  ∀ f ∈ r.faces, ∀ fm ∈ r.forms, fm.node ≠ f.2.2 →
    ∀ x ∈ r.below (r.exprs.length + 1) f.2.2, x ∉ r.below (r.exprs.length + 1) fm.map

/-- **Every node of the expressions refers to earlier nodes only.** -/
def Record.ExprsBackward (r : Record) : Prop :=
  ∀ (i : ℕ) (h : i < r.exprs.length), ∀ c ∈ (r.exprs[i]).refs, c < i

/-- **The contents of the faces are free**: no two faces share a content node, and no node of the expressions refers
to the content of a face. -/
def Record.ContentsFree (r : Record) : Prop :=
  (r.faces.map fun f => f.2.2).Nodup ∧ ∀ f ∈ r.faces, f.2.2 ∉ r.exprs.flatMap ENode.refs

/-- **The legs of a content stand at the items of its reading** (Step 1 (c)): the content of every face is a vector
whose target items are, item by item of the reading, lists of items of the program of the length of the item's
string. -/
def Record.ContentItems (K : RecordKit) (r : Record) : Prop :=
  ∀ f ∈ r.faces, ∃ its : List (List SymPlGH.Paper.Section14Record.Item),
    r.exprLegs K f.2.2 = some ([], its.flatten) ∧
    List.Forall₂ (fun (it : RItem) (l : List SymPlGH.Paper.Section14Record.Item) =>
      (itemsWord r.program l).length = (r.program.word it.node).length) (Record.faceReading f) its

/-- **Every fixed scalar of the expressions lies below the content of a face or below the map of a form.** -/
def Record.ScalarsReached (r : Record) : Prop :=
  ∀ (i : ℕ) (h : i < r.exprs.length), (∃ c a, r.exprs[i] = .scalar c a) →
    (∃ f ∈ r.faces, i ∈ r.below (r.exprs.length + 1) f.2.2) ∨
      ∃ fm ∈ r.forms, i ∈ r.below (r.exprs.length + 1) fm.map

/-- **The composites of the expressions typecheck**: at an application and a composition the target of the first
is the source of the second, rotations act on vectors, and the transports and the map of a rotated form fit: the
transports compose, the last `k` source letters of the left one and the first `k` target letters of the right one are
the string `Q` bent round, the rest of their targets is the source of the map, and the map starts with `Q^∨`. -/
def Record.ExprTyped (K : RecordKit) (r : Record) : Prop :=
  ∀ (i : ℕ) (h : i < r.exprs.length), match r.exprs[i] with
    | .apply m a => (nodeValue K r a).tgt = (nodeValue K r m).src
    | .mcomp a b => (nodeValue K r a).tgt = (nodeValue K r b).src
    | .rotate a _ => (nodeValue K r a).src = []
    | .rotMap tR tL j k =>
      (nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k) ++ (nodeValue K r tL).tgt =
          (nodeValue K r tR).src ++ (nodeValue K r tL).tgt.drop k ∧
        ((nodeValue K r tR).tgt.take k).length = k ∧ k ≤ (nodeValue K r tL).src.length ∧
        (nodeValue K r tL).src.drop ((nodeValue K r tL).src.length - k) = (nodeValue K r tR).tgt.take k ∧
        (nodeValue K r tR).tgt.drop k ++ (nodeValue K r tL).tgt.drop k = (nodeValue K r j).src ∧
        (nodeValue K r j).tgt.take k = SymPlGH.NativeOwner.WordNode.dualWord ((nodeValue K r tR).tgt.take k)
    | _ => True

mutual
/-- **The items of a tree in contour order**: the near side of a crossing, the items below it, its far side; a readout
leaf. -/
def RTree.ritems : RTree → List RItem
  | .equality cs => cs.ritems
  | .crossing key p _ c => ⟨key, some false, p⟩ :: (c.ritems ++ [⟨key, some true, p⟩])
  | .readout key _ p _ => [⟨key, none, p⟩]
  | .corner _ => []

/-- The items of a forest in contour order. -/
def RForest.ritems : RForest → List RItem
  | .nil => []
  | .cons t rest => t.ritems ++ rest.ritems
end

/-- **The items of the stretch on the edge of a dart**: those of its hanging trees, in order. -/
def Record.stretchItems (r : Record) (d : ℕ) : List RItem :=
  ((r.stretches.lookup d).getD []).flatMap fun t => t.2.ritems

/-- **The entry of every dart of a face starts with the items of the stretch on its edge** (then the items of the
sector where the walk turns). -/
def Record.EntriesStart (r : Record) : Prop :=
  ∀ f ∈ r.faces, ∀ a ∈ f.1.zip f.2.1, r.stretchItems (r.graph.right.getD a.1 0) <+: a.2

/-- The tensor product of the base vectors of a base-vector form, the right side first (absent ones are `1`). -/
def RecordKit.baseOf (K : RecordKit) (right left : Option ℕ) : NVal :=
  ((right.map K.base).getD NVal.unit).tensor ((left.map K.base).getD NVal.unit)

/-- **The base-vector forms of a record are sound** (proof of Lemma 14.23, `Boxes`): every stored form names a node
and a map of the expressions, whose source is the string of the base vectors of the form; the node is the map
applied to these base vectors, at every valid index list
of its target; the map commutes with the passages of both colours; and the content of every face has a form. -/
def Record.FormsSound (K : RecordKit) (Kt : OpenKit) (r : Record) : Prop :=
  (∀ f ∈ r.forms, f.node < r.exprs.length ∧ f.map < r.exprs.length ∧
    (nodeValue K r f.map).src = (K.baseOf f.right f.left).tgt ∧
    (∀ o, Valid K.A.dim (nodeValue K r f.node).tgt o →
      (nodeValue K r f.node).f o [] = (NVal.comp K.A.dim (K.baseOf f.right f.left) (nodeValue K r f.map)).f o []) ∧
    ∀ s : Bool, IsNaturalMap Kt.dim Kt.q (Kt.pass s) (nodeValue K r f.map).src (nodeValue K r f.map).tgt
      (nodeValue K r f.map).f) ∧
  ∀ face ∈ r.faces, ∃ f ∈ r.forms, f.node = face.2.2

mutual
/-- The orientation of the crossing with the given key in a tree (`true` for the inverse passage). -/
def RTree.invOf (key : ℕ) : RTree → Option Bool
  | .equality cs => RForest.invOf key cs
  | .crossing k _ inv c => if k = key then some inv else RTree.invOf key c
  | .readout _ _ _ _ => none
  | .corner _ => none

/-- The orientation of the crossing with the given key in a forest. -/
def RForest.invOf (key : ℕ) : RForest → Option Bool
  | .nil => none
  | .cons t rest => (RTree.invOf key t).orElse fun _ => RForest.invOf key rest
end

/-- **The string that an item of a reading reads**: the near side of a crossing the dual of the string of the crossing,
its far side that string (the string of its node, or its dual for the inverse passage), a readout leaf the string of
its node. -/
def Record.itemWord (r : Record) (it : RItem) : Word :=
  let inv := ((r.rtrees.map (RTree.invOf it.key)).reduceOption.headD false)
  match it.side with
  | some false => SymPlGH.NativeOwner.WordNode.dualWord (crossWord r.program it.node inv)
  | some true => crossWord r.program it.node inv
  | none => r.program.word it.node

/-- **The item of the program that an item of a reading reads**: the node of the crossing, read as its dual on the near
side and forwards on the far side for the passage (the other way round for the inverse passage), the node of a readout
leaf forwards. -/
def Record.itemOf (r : Record) (it : RItem) : SymPlGH.Paper.Section14Record.Item :=
  let inv := ((r.rtrees.map (RTree.invOf it.key)).reduceOption.headD false)
  match it.side with
  | some false => .node it.node (!inv)
  | some true => .node it.node inv
  | none => .node it.node false

/-- **The syntactic invariants of a record of the run**: the program refers backwards; the trees are in normal form,
refer to the program and their readout leaves fit; the items are keyed; the expressions are typed, refer to the program, refer
to earlier nodes, each node at most once as an argument and at most once as a map, no node refers to the content of a face, the legs of a content stand at the items of its reading,
and they typecheck at their composites; the stretches are keyed by distinct darts; no dart lies
in two faces, nor twice in one; the keys of the trees are distinct; no node of the program has the empty word; the map of a form has the target items of its node, is referred to by
no node as an argument (and as a map only by the node of its form) and is no content, and no two forms are of one node or share a map; the wires of the forms are in the banks of their sides, and their maps are generated; a fixed tensor or map of the kit stands
at most at `K.arity` letters; the entry of every dart of a face starts with the items of the stretch on its edge; every item of a reading is an
item of a tree, with its node; the stretches lie on edges of shaded faces; the letters of the
content of a face have the dimensions of the letters of its reading; the nodes below the contents and the maps are
visited once each; and the letters of a content are the strings of the items of its reading. -/
structure RunInv (K : RecordKit) (r : Record) : Prop where
  backward : Backward r.program
  normal : r.TreesNormal
  treesBelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length
  fit : ∀ t ∈ r.trees, t.ReadoutsFit r.program
  keyed : r.ItemsKeyed
  typed : r.WellTyped K
  exprsBelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length
  exprLinear : r.ExprsLinear
  exprBackward : r.ExprsBackward
  contentsFree : r.ContentsFree
  contentItems : r.ContentItems K
  stretchesKeyed : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches, s.1 < r.graph.count
  facesNodup : (r.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count) ∧
    ∀ f ∈ r.faces, f.2.1.length = f.1.length
  keysNodup : (r.rtrees.flatMap RTree.keys).Nodup
  wordsNonempty : ∀ p < r.program.length, r.program.word p ≠ []
  formItems : ∀ fm ∈ r.forms, ∃ src tgt, r.exprLegs K fm.node = some ([], tgt) ∧
    r.exprLegs K fm.map = some (src, tgt)
  mapsFree : ∀ fm ∈ r.forms, fm.map ∉ r.exprs.flatMap ENode.argRefs ∧
    (fm.map ∈ r.exprs.flatMap ENode.mapRefs → ∃ b, r.exprs[fm.node]? = some (.apply fm.map b)) ∧
    ∀ f ∈ r.faces, fm.map ≠ f.2.2
  formsNodup : (r.forms.map BVForm.node).Nodup ∧ (r.forms.map BVForm.map).Nodup
  formsInBanks : ∀ fm ∈ r.forms, (∀ N, fm.right = some N → K.bank true (K.wire N)) ∧
    ∀ N, fm.left = some N → K.bank false (K.wire N)
  formsGen : ∀ fm ∈ r.forms,
    K.gen (nodeValue K r fm.map).src (nodeValue K r fm.map).tgt (nodeValue K r fm.map).f
  exprTyped : r.ExprTyped K
  entriesStart : r.EntriesStart
  itemsOfTrees : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems
  fixedArity : ∀ e ∈ r.exprs, match e with
    | .fixed _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
    | .fixedMap _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
    | _ => True
  stretchesShaded : ∀ s ∈ r.stretches, r.graph.shaded.getD s.1 false = true
  contentLetters : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt.map (fun a => K.A.dim a.1) =
    (Record.faceReading f).flatMap fun it => (r.itemWord it).map fun a => K.A.dim a.1
  belowSep : r.BelowSep
  contentWord : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt = (Record.faceReading f).flatMap r.itemWord

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The readout leaves read below the program**: every readout leaf of every tree of the record has depth at most
the length of the program. -/
def Record.ReadoutDepths (r : Record) : Prop :=
  ∀ t ∈ r.trees, ∀ y ∈ t.readoutLeaves, y.2.2.2 ≤ r.program.length

/-- **A record of the run of the instance `x`**: it keeps the invariants of the run, and its readout leaves have
depths at most the length of its program; it has at most `2|G|` tree
leaves, at most `2|E|` darts and at most `4q` darts; the kit has the `n ≥ 1` colours of the instance; its corner
leaves and vertices are together half its darts; four times its readout leaves with its darts are at most `4|V| + 2|E|` (at most `|V|`
readout leaves at the entrance, at most one more for each four darts removed); it describes (with some naming of its legs) an unmarked open state
with the invariant and no ghost (`OState.Clean`); its program writes words of the listed letters; its base-vector forms are sound; and
`Z_W(G,w) = n^q` times the value of that state. -/
def Holds (x : Input D) (r : Record) : Prop :=
  RunInv K r ∧ r.ReadoutDepths ∧ r.treeLeaves ≤ 2 * gsize D x ∧ r.graph.count ≤ 2 * edges D x ∧ r.graph.count ≤ 4 * r.q ∧
    Kt.q = n ∧ 0 < n ∧ 2 * (r.treeCorners + r.vertexTrees.length) = r.graph.count ∧
    4 * r.treeReadouts + r.graph.count ≤ 4 * vertices D x + 2 * edges D x ∧
    ∃ (nm : Naming) (Dt : Type) (_ : Fintype Dt) (_ : DecidableEq Dt) (st : OState Dt),
    Denotes Kt K r nm st ∧ UInv Kt letters decs PM st ∧ st.Clean ∧
      (∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) ∧ r.FormsSound K Kt ∧
      value D x = (n : ℂ) ^ r.q * uvalue Kt st

end Instance

/-! ## The moves -/

/-- **The five moves** of Lemma 14.5 without protected vertices. -/
inductive MoveKind
  | contraction
  | shadedBigon
  | unshadedBigon
  | shadedLeaf
  | unshadedLeaf
  deriving DecidableEq

/-- The number of shaded faces that a move removes. -/
def MoveKind.delta : MoveKind → ℕ
  | .contraction => 0
  | .shadedBigon => 1
  | .unshadedBigon => 1
  | .shadedLeaf => 1
  | .unshadedLeaf => 0

namespace DartCode

variable (c : DartCode)

/-- The rotation at the vertices. -/
def L (i : ℕ) : ℕ := c.left.getD i 0
/-- The pairing of the two darts of an edge. -/
def R (i : ℕ) : ℕ := c.right.getD i 0
/-- The walk of the faces. -/
def F (i : ℕ) : ℕ := c.L (c.R i)
/-- The colour of the face of a dart. -/
def shadedAt (i : ℕ) : Bool := c.shaded.getD i false
/-- Two darts lie on one cycle of a map of the darts (within `count` steps). -/
abbrev SameCycle (f : ℕ → ℕ) (i j : ℕ) : Prop := (List.range (c.count + 1)).any (fun k => f^[k] i == j) = true

end DartCode

/-- The darts of the outer face of a record (its first face). -/
def Record.outerDarts (r : Record) : List ℕ := (r.faces.headD ([], [], 0)).1

/-- **A move applies at the dart `d`** of a record, read on its dart code: a vertex of degree two with two distinct
neighbours (contraction); a bigon other than the outer face whose two edges have different faces on their other
sides, shaded or unshaded; a doubled leaf whose bigon is not the outer face, shaded or unshaded (an unshaded one with
a hub of degree at least four). -/
def Applies (r : Record) : MoveKind → ℕ → Prop
  | .contraction, d => d < r.graph.count ∧ r.graph.L (r.graph.L d) = d ∧ r.graph.L d ≠ d ∧
      ¬ r.graph.SameCycle r.graph.L (r.graph.R d) (r.graph.R (r.graph.L d))
  | .shadedBigon, d => d < r.graph.count ∧ r.graph.F (r.graph.F d) = d ∧ r.graph.F d ≠ d ∧
      d ∉ r.outerDarts ∧ r.graph.shadedAt d = true ∧
      ¬ r.graph.SameCycle r.graph.F (r.graph.R d) (r.graph.R (r.graph.F d))
  | .unshadedBigon, d => d < r.graph.count ∧ r.graph.F (r.graph.F d) = d ∧ r.graph.F d ≠ d ∧
      d ∉ r.outerDarts ∧ r.graph.shadedAt d = false ∧
      ¬ r.graph.SameCycle r.graph.F (r.graph.R d) (r.graph.R (r.graph.F d))
  | .shadedLeaf, d => d < r.graph.count ∧ r.graph.L (r.graph.L d) = d ∧ r.graph.L d ≠ d ∧
      r.graph.L (r.graph.R d) = r.graph.R (r.graph.L d) ∧ d ∉ r.outerDarts ∧
      r.graph.shadedAt d = true
  | .unshadedLeaf, d => d < r.graph.count ∧ r.graph.L (r.graph.L d) = d ∧ r.graph.L d ≠ d ∧
      r.graph.L (r.graph.R d) = r.graph.R (r.graph.L d) ∧ d ∉ r.outerDarts ∧
      r.graph.shadedAt d = false ∧ 4 ≤ ((List.range r.graph.count).filter fun i =>
        decide (r.graph.SameCycle r.graph.L (r.graph.R d) i)).length

section Specs

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A move on records** (Lemmas 14.8 to 14.11, each followed by Lemma 14.22): at a dart where its configuration
applies, a record of the run at exponent `q` becomes the value `0` (`none`: a detached tree vanishes) or a record of
the run at exponent `q - δ`, with four darts fewer, at most `83|G| + 32` more program nodes, at most `7(36|G| + 20)`
more expression nodes, at most one more readout leaf, and corner leaves and vertices together half its darts. -/
def MoveSpec (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    match op r d with
    | none => value D x = 0
    | some r' => Holds D K Kt letters decs PM x r' ∧ r'.q + kind.delta = r.q ∧
        r'.graph.count + 4 = r.graph.count ∧
        r'.programNodes ≤ r.programNodes + 83 * gsize D x + 32 ∧
        r'.exprNodes ≤ r.exprNodes + 7 * (36 * gsize D x + 20) ∧
        r'.treeReadouts ≤ r.treeReadouts + 1 ∧ 2 * (r'.treeCorners + r'.vertexTrees.length) = r'.graph.count

/-- **The value of a closed tree of one side** on the string of its contour: the sum over the colour of its root. -/
def closedTreeValue (Kt : OpenKit) (s : Bool) (ws : WordProgram) (nm : Naming) (t : RTree) (ℓ : ℕ → ℕ) : ℂ :=
  ∑ p : Fin Kt.q, CTree.val (Kt.strand s) (t.toCTree ws nm) p.val (fun _ => 0) ℓ

/-- **Lemma 14.22 on records**: a test of the closed trees of each side (well formed, of the listed readouts of
that side) that returns `none` exactly when the value
is `0`, and otherwise a displacement wire `N` such that the map `φ_ψ` of the kit (`detached t N`) applied to the base
vector of `N` (`baseVal N`, on the string of `N`), times the fixed scalar `scale N` of the kit, has the value of the tree at every valid index list of the legs of
its contour, read in the opposite order (the box seen from the face in which the tree lies); the test is
computed in polynomial time from the side, the tree and the program. -/
def DetachedSpec (baseVal : ℕ → NVal) (scale : ℕ → ℕ) : Prop :=
  ∃ test : Bool × RTree × WordProgram → Option ℕ,
    (∀ (s : Bool) (t : RTree) (r : Record) (nm : Naming), RunInv K r → t ∈ r.trees →
      (t.toCTree r.program nm).leaves = [] → (t.toCTree r.program nm).WF (Kt.strand s) letters →
      (t.toCTree r.program nm).DecsIn (decs s) → (t.toCTree r.program nm).legs.Nodup →
      (test (s, t, r.program) = none ↔ ∀ ℓ : ℕ → ℕ,
        Valid Kt.dim ((t.toCTree r.program nm).word (Kt.strand s)) ((t.toCTree r.program nm).legs.map ℓ) →
        closedTreeValue Kt s r.program nm t ℓ = 0) ∧
      ∀ N, test (s, t, r.program) = some N → ∀ ℓ : ℕ → ℕ,
        Valid Kt.dim ((t.toCTree r.program nm).word (Kt.strand s)) ((t.toCTree r.program nm).legs.map ℓ) →
        K.const (scale N) * (NVal.comp K.A.dim (baseVal N) (K.detached t r.program N)).f
          (((t.toCTree r.program nm).legs).map ℓ).reverse [] = closedTreeValue Kt s r.program nm t ℓ) ∧
    ∃ treeBits : BitEncoding (Bool × RTree × WordProgram),
      PolytimeComputable treeBits (optionBitEncoding natBitEncoding) test

/-- **The detached trees of the expressions are small**: every tree of a node `detached t N` has fewer than `8g`
nodes (the expansion of Section 14.10 replaces it by a tree with fewer than `8|G|` nodes). -/
def Record.DetachedSmall (r : Record) (g : ℕ) : Prop :=
  ∀ e ∈ r.exprs, ∀ (t : RTree) (N : ℕ), e = .detached t N → t.nodes < 8 * g

/-- **A move keeps the detached trees small**: at a record of the run whose detached trees are small, where the
configuration of the move applies, the record that the move produces has small detached trees. -/
def MoveSpecDetached (kind : MoveKind) (op : Record → ℕ → Option Record) : Prop :=
  ∀ (x : Input D) (r : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d →
    r.DetachedSmall (gsize D x) → ∀ r', op r d = some r' → r'.DetachedSmall (gsize D x)

/-- **Lemma 14.5 on records**: a record of the run whose remaining graph has an edge has a dart at which one of the
five moves applies. -/
def SelectionSpec : Prop :=
  ∀ (x : Input D) (r : Record), Holds D K Kt letters decs PM x r → 0 < r.graph.count →
    ∃ kind d, Applies r kind d

/-- The code of a move. -/
def MoveKind.code : MoveKind → ℕ
  | .contraction => 0
  | .shadedBigon => 1
  | .unshadedBigon => 2
  | .shadedLeaf => 3
  | .unshadedLeaf => 4

/-- **The programs of a step**: the selection returns the code of a move and a dart where it applies, or nothing
exactly when no move applies (with `SelectionSpec`, exactly when a record of the run has no dart); each move is computed in polynomial time on the bit encoding of
records (`recordData`, the fields as nested pairs and lists). -/
def StepPrograms (ops : MoveKind → Record → ℕ → Option Record) (select : Record → Option (ℕ × ℕ)) : Prop :=
  (∀ r, select r = none ↔ ¬ ∃ kind d, Applies r kind d) ∧
  (∀ r c d, select r = some (c, d) → ∃ kind, kind.code = c ∧ Applies r kind d) ∧
  PolytimeComputable recordData (optionBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)) select ∧
  ∀ kind, PolytimeComputable (prodBitEncoding recordData natBitEncoding) (optionBitEncoding recordData)
    (fun a => ops kind a.1 a.2)

end Specs

end SymPlGH.Paper.Section14Record
