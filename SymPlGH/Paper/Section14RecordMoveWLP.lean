module

public import SymPlGH.Paper.Section14RecordDartCodeLinv
public import SymPlGH.Paper.Section14RecordFormsRotate
public import SymPlGH.Paper.Section14RecordMoveShadedString

/-!
# The unshaded doubled leaf on records (Lemma 14.11, one term)

The move of Lemma 14.11 at a doubled leaf whose bigon is unshaded, written on the record of the diagram (proof of
Lemma 14.23), for one term of the content of the bigon. The leaf vertex `u` has the darts `d` and `L d`; the hub has
the darts `R d` and `R (L d) = L (R d)`, the corner `P_x` at `R (L d)` and the corner `P_z` at the dart `L⁻¹ (R d)`.
After the clearing (the leg of `P_x` cleared, the readouts of the hub that lie in the bigon moved into the stretch),
the tree of the hub is rooted at `P_x` and is an equality tensor whose first leg is the leg of `P_z`, crossed by one
string `U` or by none, or (when the hub has no further legs) that leg alone (`hubSplit`); the bigon reads the near side of that crossing and the string `Y` of the stretch, and the
unshaded face beyond the leg of `P_z` reads its far side. The readings of the unshaded faces are stored by entries, one
for each dart of the face.

The move (`wlpStep`):

* the remaining graph loses the four darts of the two edges of the leaf, and the rotation at the hub bridges the gap
  (`leafGraph`);
* the tree of the leaf becomes a hanging tree of the stretch on the edge before `P_z`, after the stretches of the two
  edges of the leaf (`leafStretches`);
* the leg of `P_z` is removed from the tree of the hub, which is rooted at the corner that the hub keeps in the shaded
  face, and the readout leaf `k` of (B2) on `N^∨` is attached by its equality tensor (`hubAfter`);
* the bigon disappears; in the face beyond the leg of `P_z` the entry of `P_z` reads the string `Y` and the readout
  after the items of the stretch on the edge before `P_z`, and the far side of `U` is dropped from its reading
  (`dropSide`), and its content is its old content juxtaposed with the emitted vector of the term and
  closed along `U` (`beyondNodes`).

The emitted vector of the term, with the program nodes of its strings, is given by the kit of the system
(`LeafEmission`, (B5)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The darts -/

namespace DartCode

variable (c : DartCode)

/-- The darts of the move at a doubled leaf at `d`: the two darts of the leaf vertex and their mates at the hub. -/
def leafGone (d i : ℕ) : Bool :=
  decide (i = d) || decide (i = c.L d) || decide (i = c.R d) || decide (i = c.R (c.L d))

/-- The surviving darts. -/
def leafKeep (d : ℕ) (i : ℕ) : Bool := !c.leafGone d i

/-- **The rotation after the move**: the gap of the first mate at the hub is bridged to the successor of the
second. -/
def leafLeft (d : ℕ) (i : ℕ) : ℕ := if c.L i = c.R d then c.L (c.R (c.L d)) else c.L i

/-- The number of a surviving dart after the move. -/
def leafRank (d : ℕ) (i : ℕ) : ℕ := rankBelow (c.leafKeep d) i

/-- The corner `P_z` of the hub: the dart before the first mate. -/
def leafKi (d : ℕ) : ℕ := c.Linv (c.R d)

/-- The corner `P_x` of the hub: the second mate. -/
def leafR₂ (d : ℕ) : ℕ := c.R (c.L d)

/-- **The remaining graph after the move** at the doubled leaf at `d`: the corner at `P_z` is the one corner that the
hub keeps in the shaded face, and it takes the name of `P_x`. -/
def leafGraph (d : ℕ) : DartCode :=
  { c.restrict (c.leafKeep d) (c.leafLeft d) c.R with
    cornerNames := (c.restrict (c.leafKeep d) (c.leafLeft d) c.R).cornerNames.set (c.leafRank d (c.leafKi d))
      (c.cornerNames.getD (c.leafR₂ d) 0) }

end DartCode

/-! ## The trees -/

/-- **The cleared tree of the hub**: an equality tensor whose first leg is the leg of the corner `P_z`, crossed by the
string `U` (the key, the node and the orientation of the crossing) or by no string, the name of the corner, and the
further legs. -/
def hubSplit : RTree → Option (Option (ℕ × ℕ × Bool) × ℕ × RForest)
  | .equality (.cons (.crossing k p inv (.corner cz)) th) => some (some (k, p, inv), cz, th)
  | .equality (.cons (.corner cz) th) => some (none, cz, th)
  | .crossing k p inv (.corner cz) => some (some (k, p, inv), cz, .nil)
  | .corner cz => some (none, cz, .nil)
  | _ => none

/-- **The tree of the hub after the move**: the readout leaf `k` of (B2) with key `key` on the node `p` attached by
the equality tensor (when the term has a displacement wire), and the further legs; the readout leaf alone when there
are no further legs. -/
def hubAfter : Option (ℕ × ℕ × ℕ) → RForest → RTree
  | some (key, k, p), .nil => .readout key k p 0
  | some (key, k, p), th => .equality (.cons (.readout key k p 0) th)
  | none, .cons t .nil => t
  | none, th => .equality th

/-- The stretch of a record on the edge of a dart. -/
def Record.stretchAt (r : Record) (i : ℕ) : List (Bool × RTree) := (r.stretches.lookup i).getD []

/-- The tree of the vertex of a record with the root dart `i`. -/
def Record.vertexTreeAt (r : Record) (i : ℕ) : RTree := (r.vertexTrees.lookup i).getD (.equality .nil)

/-- **The hanging trees of the leaf**: the stretch on the edge of `R d`, the tree of the leaf, and the stretch on the
edge of `L d`. -/
def Record.leafInterval (r : Record) (d : ℕ) : List (Bool × RTree) :=
  r.stretchAt (r.graph.R d) ++ (r.graph.shore.getD d false, r.vertexTreeAt d) :: r.stretchAt (r.graph.L d)

/-- **The stretches after the move**: one entry for every surviving dart of a shaded face, numbered by rank; the hanging
trees of the leaf end the stretch on the edge before `P_z`. -/
def Record.leafStretches (r : Record) (d : ℕ) : List (ℕ × List (Bool × RTree)) :=
  ((List.range r.graph.count).filter fun i => r.graph.leafKeep d i && r.graph.shadedAt i).map fun i =>
    (r.graph.leafRank d i,
      if i = r.graph.R (r.graph.leafKi d) then r.stretchAt i ++ r.leafInterval d else r.stretchAt i)

/-- **The trees of the vertices after the move**: the hub, rooted at the corner it keeps, then the other vertices
except the leaf, their root darts numbered by rank. -/
def Record.leafVertexTrees (r : Record) (d : ℕ) (hub : RTree) : List (ℕ × RTree) :=
  (r.graph.leafRank d (r.graph.leafKi d), hub) ::
    ((r.vertexTrees.filter fun v => !(decide (v.1 = d) || decide (v.1 = r.graph.leafR₂ d))).map fun v =>
      (r.graph.leafRank d v.1, v.2))

/-! ## The readings -/

/-- The letters of a list of items. -/
def itemsLetters (ws : WordProgram) (rd : List RItem) : ℕ := (rd.map fun it => (ws.word it.node).length).sum

/-- An item is the given side of the crossing with the given key. -/
def isSide (key : ℕ) (far : Bool) (it : RItem) : Bool := decide (it.key = key) && decide (it.side = some far)

/-- The items of a side of the crossing by `U` removed (none without `U`). -/
def dropSide : Option (ℕ × ℕ × Bool) → Bool → List RItem → List RItem
  | some (k, _, _), far, l => l.filter fun it => !isSide k far it
  | none, _, l => l

/-- The items of the readout leaf of (B2), if any. -/
def readoutItems : Option (ℕ × ℕ × ℕ) → List RItem
  | some (key, _, p) => [⟨key, none, p⟩]
  | none => []

/-- **The content of the face beyond the leg of `P_z` after the move**, written after `base` nodes: the old content
`ρ` (on the reading, the entries against the order of the darts) rotated to start at the far side of `U` (after
`k₁` letters), the emitted vector `E` beside it, the closing along
`U` after `k₂` letters (the strings of the stretch and of the readout; no closing without `U`), and the rotation back
by `k₃` letters. -/
def beyondNodes (base ρ E k₁ k₂ k₃ : ℕ) : Option (ℕ × ℕ × Bool) → List ENode
  | some (_, pU, _) => [.rotate ρ k₁, .juxt E base, .close (base + 1) k₂ pU, .rotate (base + 2) k₃]
  | none => [.rotate ρ k₁, .juxt E base, .rotate (base + 1) 0, .rotate (base + 2) k₃]

/-! ## The kit of the emitted vectors -/

/-- **The emitted vectors of the kit** at the doubled leaf at `d` of a record (B5): the program nodes written for the
term (the wire of the readout of (B2) among them), the expression nodes of the emitted vector (the last one is the
emitted vector, on the string of the stretch, the dual of the displacement wire and the string `U`), with their
base-vector forms, and the listed readout of (B2) with the node of its string, absent without displacement wire. -/
structure LeafEmission where
  prog : Record → ℕ → WordProgram
  exprs : Record → ℕ → List ENode
  forms : Record → ℕ → List BVForm
  readout : Record → ℕ → Option (ℕ × ℕ)

/-! ## The move -/

/-- A key used by no tree and no item of a record. -/
def Record.freshKey (r : Record) : ℕ :=
  ((r.trees.flatMap RTree.keys) ++ r.allItems.map RItem.key).foldr max 0 + 1

/-- The face of a record that contains a dart. -/
def Record.faceWith (r : Record) (i : ℕ) : List ℕ × List (List RItem) × ℕ :=
  (r.faces.find? fun f => decide (i ∈ f.1)).getD ([], [], 0)

/-! ## The content of the face beyond, with its base-vector form -/

section Content

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The node of the program of an item and the orientation of its side**: a side of a crossing reads the string of
its node through the passage of the crossing (the near side the dual), a readout leaf the string of its node. -/
def Record.wlpItemPair (r : Record) (it : RItem) : ℕ × Bool :=
  (it.node, match it.side with
    | some false => !((r.rtrees.map (RTree.invOf it.key)).reduceOption.headD false)
    | some true => (r.rtrees.map (RTree.invOf it.key)).reduceOption.headD false
    | none => false)

/-- The items read backwards and each turned: their string is the dual of the string of the items. -/
def wlpDualPairs (l : List (ℕ × Bool)) : List (ℕ × Bool) := l.reverse.map fun x => (x.1, !x.2)

/-- The node of the program for the dual of the string of the items `l` (written by `pushAll`), and the program with
it. -/
def wlpDualNode (ws : WordProgram) (l : List (ℕ × Bool)) : ℕ × WordProgram :=
  ((pushAll ws (wlpDualPairs l)).1.getD 0, (pushAll ws (wlpDualPairs l)).2)

/-- **The rotation of the node of a form by the letters of the items `l`**, across one node of the program for the
dual of their string (`rotateNodes`, `rotateForm`); nothing for no items. -/
def wlpRotStep (ops : KitFormOps K Kt letters bank Gen) (s : Record) (fm : BVForm) : List (ℕ × Bool) →
    Record × BVForm
  | [] => (s, fm)
  | x :: l =>
    ((({ s with program := (wlpDualNode s.program (x :: l)).2 } : Record)).pushExprs
        (rotateNodes ops { s with program := (wlpDualNode s.program (x :: l)).2 } fm
          (wlpDualNode s.program (x :: l)).1 (itemsString s.program (x :: l)).length),
      rotateForm ops { s with program := (wlpDualNode s.program (x :: l)).2 } fm (wlpDualNode s.program (x :: l)).1)

/-- The letter nodes of the program for a list of wires. -/
def wlpWireNodes (K : RecordKit) (ws : List ℕ) : List (WordNode ℕ ℕ) :=
  ws.map fun b => .letter (K.wire b).1 (K.wire b).2

/-- The wires of two optional sides, the right one first. -/
def wlpOptWires (R L : Option ℕ) : List ℕ := R.toList ++ L.toList

/-- **The juxtaposition of the nodes of two forms** (`juxtNodes`): the letters of the bank wires of the gathered form
and of the two forms are written to the program, then the gathering map of the kit on them. -/
def wlpJuxtStep (ops : KitFormOps K Kt letters bank Gen) (s : Record) (f₁ f₂ : BVForm) : Record × BVForm :=
  let R := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  let L := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  let src := wlpOptWires R L
  let tgt := wlpOptWires f₁.right f₁.left ++ wlpOptWires f₂.right f₂.left
  let n₀ := s.program.length
  let g := s.exprs.length
  (({ s with program := s.program ++ wlpWireNodes K (src ++ tgt) } : Record).pushExprs
      ([.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left) ((List.range src.length).map (n₀ + ·))
          ((List.range tgt.length).map (n₀ + src.length + ·))] ++
        juxtNodes (g + 1) f₁ f₂ g (ops.gatherConst f₁.right f₁.left f₂.right f₂.left)),
    ⟨g + 4, R, L, g + 3⟩)

/-- **The closing of the node of a form along `U`** at the letter `pos`: the string closed is the string read
against the far side of the crossing by `U` (a dual of its node written for the passage), the map and then the node
closed (`formSound_close`); nothing without `U`. -/
def wlpCloseStep (s : Record) (fm : BVForm) (pos : ℕ) : Option (ℕ × ℕ × Bool) → Record × BVForm
  | some (_, p, inv) =>
    let s₀ : Record := if inv then s else { s with program := s.program ++ [.dual p] }
    let p₀ := if inv then p else s.program.length
    (s₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀],
      ⟨s₀.exprs.length + 1, fm.right, fm.left, s₀.exprs.length⟩)
  | none => (s, fm)

/-- The items of the face beyond before the far side of `U`: the entries after that of `P_z`, then the items of the
stretch on the edge before `P_z`. -/
def Record.wlpPre (r : Record) (d : ℕ) : List RItem :=
  (((r.faceWith (r.graph.leafKi d)).2.1.drop ((r.faceWith (r.graph.leafKi d)).1.idxOf (r.graph.leafKi d) + 1)).reverse.flatten) ++
    r.stretchItems (r.graph.R (r.graph.leafKi d))

/-- The number of items of the far side of `U` (one, or none without `U`). -/
def wlpUSide : Option (ℕ × ℕ × Bool) → ℕ
  | some _ => 1
  | none => 0

/-- The items of the face beyond after the far side of `U`: the rest of the entry of `P_z`, then the entries before
it. -/
def Record.wlpSuf (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) : List RItem :=
  ((((r.faceWith (r.graph.leafKi d)).2.1.getD ((r.faceWith (r.graph.leafKi d)).1.idxOf (r.graph.leafKi d)) []).drop
      (r.stretchItems (r.graph.R (r.graph.leafKi d))).length).drop (wlpUSide U)) ++
    (((r.faceWith (r.graph.leafKi d)).2.1.take ((r.faceWith (r.graph.leafKi d)).1.idxOf (r.graph.leafKi d))).reverse.flatten)

/-- **The content of the face beyond after the move, with its base-vector form** (Lemma 14.11 with Lemma 14.23,
`Boxes`), written after the program and the expressions of the emitted vector: the old content `ρ` rotated by the
letters before the far side of `U`; the emitted vector `E` beside it; the closing along `U` at the letters of the new
items; and the rotation by the letters of the new items and of the items after `U`. Returns the record with the
written program and expressions, and the form of the new content. -/
def wlpContent (ops : KitFormOps K Kt letters bank Gen) (lk : LeafEmission) (r : Record) (d : ℕ)
    (U : Option (ℕ × ℕ × Bool)) (new : List RItem) : Record × BVForm :=
  let ρ := (r.faceWith (r.graph.leafKi d)).2.2
  let s₀ : Record := { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d }
  let fρ := (r.forms.find? fun h => decide (h.node = ρ)).getD ⟨ρ, none, none, 0⟩
  let fE := (lk.forms r d).getLastD ⟨s₀.exprs.length - 1, none, none, 0⟩
  let x₁ := wlpRotStep ops s₀ fρ ((r.wlpPre d).map r.wlpItemPair)
  let x₂ := wlpJuxtStep ops x₁.1 fE x₁.2
  let x₃ := wlpCloseStep x₂.1 x₂.2 (itemsLetters s₀.program new) U
  wlpRotStep ops x₃.1 x₃.2 ((new ++ r.wlpSuf d U).map r.wlpItemPair)

end Content

/-- **The move at an unshaded doubled leaf at `d`** on a cleared record, for one term of the content of the bigon
(Lemma 14.11): `none` when the tree of the hub is not cleared. The content of the face beyond and its form are
written by `wlpContent`; the forms of the old content of the face beyond and of the bigon are dropped, and the form of
the new content is stored. -/
def wlpStep {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (lk : LeafEmission) (r : Record) (d : ℕ) : Option Record :=
  match hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with
  | none => none
  | some (U, _, th) =>
    let c := r.graph
    let ki := c.leafKi d
    let beyond := r.faceWith ki
    let key := r.freshKey
    let ro : Option (ℕ × ℕ × ℕ) := (lk.readout r d).map fun x => (key, x.1, x.2)
    let new := (r.leafInterval d).flatMap (fun t => t.2.ritems) ++ readoutItems ro
    let mF := (r.stretchItems (c.R ki)).length
    let i := beyond.1.idxOf ki
    let x := wlpContent ops lk r d U new
    let face' : List ℕ × List (List RItem) × ℕ → Option (List ℕ × List (List RItem) × ℕ) := fun f =>
      if d ∈ f.1 then none
      else if ki ∈ f.1 then
        some (f.1.map (c.leafRank d),
          (f.2.1.map (dropSide U true)).modify i (fun e => e.take mF ++ new ++ e.drop mF), x.2.node)
      else some (f.1.map (c.leafRank d), f.2.1, f.2.2)
    some
      { graph := c.leafGraph d
        vertexTrees := r.leafVertexTrees d (hubAfter ro th)
        stretches := r.leafStretches d
        faces := r.faces.filterMap face'
        program := x.1.program
        exprs := x.1.exprs
        forms := (r.forms.filter fun h => !(decide (h.node = beyond.2.2) || decide (h.node = (r.faceWith d).2.2))) ++
          [x.2]
        q := r.q }

end SymPlGH.Paper.Section14Record
