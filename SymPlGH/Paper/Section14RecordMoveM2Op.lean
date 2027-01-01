module

public import SymPlGH.Paper.Section14RecordMoveM2Darts
public import SymPlGH.Paper.Section14RecordMoveM2Word
public import SymPlGH.Paper.Section14RecordMoveM2Normal
public import SymPlGH.Paper.Section14RecordNorm
public import SymPlGH.Paper.Section14RecordMoveWLP
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRec

/-!
# The contraction on records (Lemma 14.8)

At a vertex `z` of degree two with a shaded corner at its dart `z`, with `b = R z`, `c = L z`, `rc = R c`, the dart
`ra` before `b` and `a = R ra` (proof of Lemma 14.8, on the record of Lemma 14.23):

* the first neighbour `x` (the vertex of `b`) is re-rooted at `ra`, the second `x'` (the vertex of `rc`) at `rc`
  (`RTree.rerootIn`, crossings on the path under the keys `B + key`, the items of their sides exchanged);
* the interval of hanging trees `F_b`, the tree of `z`, `F_c` (`Record.m2Interval`) moves to the end of the stretch of
  `a`; its string `Y` is written as one concatenation per piece, with a dual for each side read reversed
  (`writePieces`);
* a tree of `z` that is a leg that ends nowhere is left out of the interval; an interval without a piece writes no
  string, no crossing and no cup, and the two trees of `x` and `x'` are merged side by side (`m2Write`, `m2Merge`);
* the merged tree of `x ∪ x'` is the equality tensor of the crossing by `Y` above the tree of `x` and the tree of
  `x'` (`m2Raw`), brought to normal form (`RTree.norm`): a crossing at the root of the tree of `x` is merged with the
  crossing by `Y`, a readout leaf there absorbs it, and an equality tensor at the root of the tree of `x'` is
  spliced;
* the white face around `z` loses the darts `rc` and `z`; its dart `L b` reads after its own items the far side of
  the new crossing and the items of `rc` after the stretch of `c`; the dart `ra` reads the items of the stretch of `a`,
  the items of the moved interval, the near side of the new crossing, then the rest (`m2Entry`); the items of
  the merged crossings follow the steps of the normal form (`fuseSteps`);
* the content of the face of `ra` gets the cup of `Y` placed where the moved interval starts, as the nested cups of
  its pieces (`cupChain`), one item of the reading for each piece; so does the map of its base-vector form, which
  gives the form of the new content in place of the old one (`m2Core`);
* when the list of darts of the white face around `z` starts at `z` or at `L b`, the reading of that face after the
  move starts after the old reading of the darts from `R (L z)` on: its content is first rotated by the letters of
  those items, across a node of the program for the dual of their string (`Record.rotFace`; `m2RotStage`);
* when the tree of `x` is a leg that ends nowhere, the crossing by `Y` is removed by the normal form and the moved
  interval takes the place of the old one in the reading of the face of `ra`: after the cups the dual half `Y^∨`
  stands just before the old interval, which reads `Y`, and the two are closed against a node of the program for
  `Y^∨`, the map and then the node (`m2CloseStage`, as for `formSound_close`).

The program grows by at most two nodes for each rotated item, `#pieces - 1 + #duals` nodes, at most three for the
normal form and one for the dual of `Y`; the expressions by five nodes for the rotation, two for each piece and two
for the closing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The parts of the move -/

namespace Record

variable (r : Record)

/-- The keys used by a record: those of its trees and of its items. -/
def usedKeys : List ℕ := r.rtrees.flatMap RTree.keys ++ (r.faces.flatMap fun f => f.2.1.flatten).map RItem.key

/-- **A bound above every key of the record.** -/
def keyBound : ℕ := r.usedKeys.foldr max 0 + 1

/-- The stretch of the edge of a dart. -/
def stretchOf (i : ℕ) : List (Bool × RTree) := (r.stretches.lookup i).getD []

/-- The dart of the shaded corner of the vertex `{d, L d}`. -/
def m2z (d : ℕ) : ℕ := if r.graph.shadedAt (r.graph.L d) then d else r.graph.L d

/-- Two darts lie at one vertex (within `count` steps of the rotation). -/
def atVertex (i j : ℕ) : Bool := (List.range (r.graph.count + 1)).any fun k => r.graph.L^[k] i == j

/-- The vertex tree of the vertex of the dart `j`. -/
def treeAt (j : ℕ) : ℕ × RTree := (r.vertexTrees.find? fun v => r.atVertex v.1 j).getD (j, .equality .nil)

/-- **The vertex tree re-rooted at the dart `j`** of its vertex (kept when `j` is its root). -/
def rerootAt (B j : ℕ) : RTree :=
  if (r.treeAt j).1 = j then (r.treeAt j).2
  else (r.treeAt j).2.rerootIn B (r.graph.cornerNames.getD j 0) (.corner (r.graph.cornerNames.getD (r.treeAt j).1 0))

/-- **The interval of the contraction at `z`**: the stretch of `b = R z`, the tree of `z` as a hanging tree of the
shore of `z` (none when it is a leg that ends nowhere), the stretch of `c = L z`. -/
def m2Interval (z : ℕ) : List (Bool × RTree) :=
  r.stretchOf (r.graph.R z) ++
    (if (r.treeAt z).2.isEmptyEquality then [] else [(r.graph.shore.getD z false, (r.treeAt z).2)]) ++
    r.stretchOf (r.graph.L z)

end Record

/-- The keys of an interval of hanging trees. -/
def intervalKeys (fs : List (Bool × RTree)) : List ℕ := fs.flatMap fun f => f.2.keys

/-- The items of the contour of an interval. -/
def intervalItems (fs : List (Bool × RTree)) : List RItem := fs.flatMap fun f => f.2.ritems

/-- **The merged tree before its normal form**: the crossing with key `K₀` by the node `Y` above the tree of `x`,
beside the tree of `x'`. -/
def m2Raw (K₀ Y : ℕ) (tx tx' : RTree) : RTree := .equality (.cons (.crossing K₀ Y false tx) (.cons tx' .nil))

/-- **The string of the moved interval**: the program with the node of the string of its pieces (`writePieces`), or
the program unchanged when the interval has no piece. -/
def m2Write (ws : WordProgram) (ps : List (ℕ × Bool)) : WordProgram × ℕ :=
  if ps = [] then (ws, 0) else writePieces ws ps

/-- **The merged tree before its normal form**: with a string, the crossing by it above the tree of `x` beside the
tree of `x'` (`m2Raw`); for an interval without a piece, the two trees side by side. -/
def m2Merge (ps : List (ℕ × Bool)) (K₀ Y : ℕ) (tx tx' : RTree) : RTree :=
  if ps = [] then .equality (.cons tx (.cons tx' .nil)) else m2Raw K₀ Y tx tx'

/-- **The steps for the items**: those of the normal form, after the removal of the two sides of the new crossing when
the interval has no piece. -/
def m2Steps (ps : List (ℕ × Bool)) (K₀ : ℕ) (steps : List NormStep) : List NormStep :=
  if ps = [] then .stub K₀ 0 false :: steps else steps

/-- **An item after re-rooting**: a side of a crossing on the path of a re-rooted tree is the other side of the
crossing under the key `B + key`. -/
def relabel (B : ℕ) (newKeys : List ℕ) (it : RItem) : RItem :=
  if B + it.key ∈ newKeys then ⟨B + it.key, it.side.map (!·), it.node⟩ else it

/-- **The items after one step of the normal form**: the sides of two merged crossings become the sides of the merged
crossing (at the places of the outer one), the near side, the readout leaf and the far side of an absorbed crossing
become the new readout leaf (at the place of the near side), the sides of a removed crossing are dropped. -/
def NormStep.fuse : NormStep → List RItem → List RItem
  | .merge key k₁ k₂ _ _ P, l => l.filterMap fun it =>
      if it.key = k₁ ∧ it.side.isSome then some ⟨key, it.side, P⟩
      else if it.key = k₂ ∧ it.side.isSome then none else some it
  | .absorb key kc kr _ _ P, l => l.filterMap fun it =>
      if it.key = kc ∧ it.side = some false then some ⟨key, none, P⟩
      else if (it.key = kc ∧ it.side = some true) ∨ (it.key = kr ∧ it.side = none) then none else some it
  | .stub key _ _, l => l.filter fun it => !(decide (it.key = key) && it.side.isSome)

/-- The items after the steps of a normal form, in order. -/
def fuseSteps (steps : List NormStep) (l : List RItem) : List RItem := steps.foldl (fun l x => x.fuse l) l

/-- **The items of a dart after the contraction**, before the merged items: at `L b` its items, the far side of the
crossing by `Y` and the items of `rc` after those of the stretch of `c`; at `ra` the items of the stretch of `a`, those
of the moved interval, the near side of the crossing by `Y`, then the rest. The entries start with the items of their
stretches (`Record.EntriesStart`), of `na` and `nc` items on the edges of `a` and `c`. -/
def m2Entry (old : ℕ → List RItem) (Lb rc ra : ℕ) (na nc : ℕ) (moved : List RItem) (K₀ Y : ℕ)
    (i : ℕ) : List RItem :=
  let base := if i = Lb then old Lb ++ [⟨K₀, some true, Y⟩] ++ (old rc).drop nc else old i
  if i = ra then base.take na ++ moved ++ [⟨K₀, some false, Y⟩] ++ base.drop na else base

/-- The letters of a list of items. -/
def itemLetters (ws : WordProgram) (l : List RItem) : ℕ := (l.map fun it => (ws.word it.node).length).sum

/-- The items of a dart in a face (none off the face). -/
def faceItems (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) : List RItem := f.2.1.getD (f.1.idxOf i) []

/-- **The letter position of the moved interval** in the reading of the face of `ra` after the contraction: the items
of the darts after `ra` (the reading runs against the walk), then those of the stretch of `a`. -/
def m2CupPos (ws : WordProgram) (darts : List ℕ) (E : ℕ → List RItem) (ra : ℕ) (na : ℕ) : ℕ :=
  itemLetters ws ((darts.drop (darts.idxOf ra + 1)).reverse.flatMap E) + itemLetters ws ((E ra).take na)

/-- **The cups of the pieces, nested**: the cup of the first piece node at the letter position `i` of the node `a`,
then the cup of each further piece node just after the first strings placed, each on the node before (the first
written at `n`). The target reads the strings of the pieces, then their duals in the reverse order: the cup of their
concatenation. -/
def cupChain (ws : WordProgram) : List ℕ → ℕ → ℕ → ℕ → List ENode
  | [], _, _, _ => []
  | p :: ps, a, i, n => .placeCup p a i :: cupChain ws ps n (i + (ws.word p).length) (n + 1)

/-- The node of the last cup of a chain on `a` written from `n` (`a` itself when there is no piece). -/
def cupChainTop (ps : List ℕ) (a n : ℕ) : ℕ := if ps = [] then a else n + ps.length - 1

/-- **The contraction at the dart `d` with its cups** (Lemma 14.8 on records), before the closing of a leg that ends
nowhere. -/
def m2Core (r : Record) (d : ℕ) : Option Record :=
  let g := r.graph
  let z := r.m2z d
  let b := g.R z
  let rc := g.R (g.L z)
  let ra := g.m2ra z
  let a := g.R ra
  let Lb := g.L b
  let keep := g.m2Keep z
  let rank := rankBelow keep
  let B := r.keyBound
  let K₀ := 2 * B
  let K₁ := 2 * B + 1
  let tx := r.rerootAt B ra
  let tx' := r.rerootAt B rc
  let Fz := r.m2Interval z
  let ps := intervalPieces Fz
  let wy := m2Write r.program ps
  let nf := (m2Merge ps K₀ wy.2 tx tx').norm (wy.1, K₁)
  let steps := m2Steps ps K₀ nf.2.2
  let relab := relabel B (tx.keys ++ tx'.keys)
  let pn := pieceNodes r.program ps
  let rest := r.vertexTrees.filter fun v => !(r.atVertex v.1 b || v.1 == z || r.atVertex v.1 rc)
  let face (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
    let old := fun i => (faceItems f i).map relab
    let E := fun i => fuseSteps steps (m2Entry old Lb rc ra (r.stretchItems a).length
      (r.stretchItems (g.L z)).length (intervalItems Fz) K₀ wy.2 i)
    let darts := f.1.filter keep
    (darts.map rank, darts.map E,
      if ra ∈ f.1 then cupChainTop pn f.2.2 r.exprs.length else f.2.2)
  let cupFace := (r.faces.find? fun f => decide (ra ∈ f.1)).getD ([], [], 0)
  let cupE := fun i => fuseSteps steps (m2Entry (fun j => (faceItems cupFace j).map relab) Lb rc ra
    (r.stretchItems a).length (r.stretchItems (g.L z)).length (intervalItems Fz) K₀ wy.2 i)
  let pos := m2CupPos nf.2.1.1 (cupFace.1.filter keep) cupE ra (r.stretchItems a).length
  let form := (r.forms.find? fun fm => fm.node == cupFace.2.2).getD ⟨cupFace.2.2, none, none, cupFace.2.2⟩
  let n₀ := r.exprs.length
  let n₁ := n₀ + pn.length
  some { graph := g.m2Code z
         vertexTrees := (rank ra, nf.1) :: rest.map fun v => (rank v.1, v.2)
         stretches := ((List.range g.count).filter fun i => keep i && g.shadedAt i).map fun i =>
           (rank i, r.stretchOf i ++ if i = a then Fz else [])
         faces := r.faces.map face
         program := nf.2.1.1
         exprs := r.exprs ++ cupChain nf.2.1.1 pn cupFace.2.2 pos n₀ ++ cupChain nf.2.1.1 pn form.map pos n₁
         forms := if pn = [] then r.forms else
           r.forms.filter (fun fm => fm.node ≠ cupFace.2.2) ++
             [⟨cupChainTop pn cupFace.2.2 n₀, form.right, form.left, cupChainTop pn form.map n₁⟩]
         q := r.q }

/-! ## The parts of the contraction, the rotation and the closing -/

namespace Record

variable (r : Record) (d : ℕ)

/-- The dart `ra` of the contraction at `d`. -/
def m2Ra : ℕ := r.graph.m2ra (r.m2z d)

/-- The moved interval of the contraction at `d`. -/
def m2Fz : List (Bool × RTree) := r.m2Interval (r.m2z d)

/-- The program with the string of the pieces of the moved interval, and its node. -/
def m2Wy : WordProgram × ℕ := m2Write r.program (intervalPieces (r.m2Fz d))

/-- The tree of the first neighbour, re-rooted at `ra`. -/
def m2Tx : RTree := r.rerootAt r.keyBound (r.m2Ra d)

/-- The tree of the second neighbour, re-rooted at `R (L z)`. -/
def m2Tx' : RTree := r.rerootAt r.keyBound (r.graph.R (r.graph.L (r.m2z d)))

/-- The merged tree in normal form, with the program, the next fresh key and the steps. -/
def m2Nf : RTree × (WordProgram × ℕ) × List NormStep :=
  (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d)).norm
    ((r.m2Wy d).1, 2 * r.keyBound + 1)

/-- The steps for the items. -/
def m2St : List NormStep := m2Steps (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Nf d).2.2

/-- The nodes of the pieces of the moved interval. -/
def m2Pn : List ℕ := pieceNodes r.program (intervalPieces (r.m2Fz d))

/-- The face of `ra`. -/
def m2CupFace : List ℕ × List (List RItem) × ℕ := (r.faces.find? fun f => decide (r.m2Ra d ∈ f.1)).getD ([], [], 0)

/-- The base-vector form of the content of the face of `ra`. -/
def m2Form : BVForm :=
  (r.forms.find? fun fm => fm.node == (r.m2CupFace d).2.2).getD
    ⟨(r.m2CupFace d).2.2, none, none, (r.m2CupFace d).2.2⟩

/-- The entries of the face of `ra` after the contraction. -/
def m2CupE (i : ℕ) : List RItem :=
  fuseSteps (r.m2St d) (m2Entry (fun j => (faceItems (r.m2CupFace d) j).map
      (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)))
    (r.graph.L (r.graph.R (r.m2z d))) (r.graph.R (r.graph.L (r.m2z d))) (r.m2Ra d)
    (r.stretchItems (r.graph.R (r.m2Ra d))).length (r.stretchItems (r.graph.L (r.m2z d))).length
    (intervalItems (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 i)

/-- The letter at which the cups are placed. -/
def m2Pos : ℕ :=
  m2CupPos (r.m2Nf d).2.1.1 ((r.m2CupFace d).1.filter (r.graph.m2Keep (r.m2z d))) (r.m2CupE d) (r.m2Ra d)
    (r.stretchItems (r.graph.R (r.m2Ra d))).length

/-- **The tree of `x` is a leg that ends nowhere** and the moved interval has a piece: the cups are closed. -/
def m2Dead : Bool := (r.m2Tx d).isEmptyEquality && decide (r.m2Pn d ≠ [])

/-- The content of the face of `ra` after its cups. -/
def m2CupTop : ℕ := cupChainTop (r.m2Pn d) (r.m2CupFace d).2.2 r.exprs.length

/-- The letter after the first half of the cups: where the closing starts. -/
def m2CloseAt : ℕ := r.m2Pos d + ((r.m2Nf d).2.1.1.word (r.m2Wy d).2).length

/-- The index of the white face around `z` in the list of faces. -/
def m2WhiteIdx : ℕ := r.faces.findIdx fun f => decide (r.m2z d ∈ f.1)

/-- The white face around `z`. -/
def m2White : List ℕ × List (List RItem) × ℕ := r.faces.getD (r.m2WhiteIdx d) ([], [], 0)

/-- The items read first in the white face around `z`: those of the darts from `R (L z)` on, as nodes of the
program with their orientation. -/
def m2RotItems : List (ℕ × Bool) :=
  (((r.m2White d).2.1.drop ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).reverse.flatten).map
    r.wlpItemPair

/-- **The list of darts of the white face around `z` starts at `z` or at `L b`** (`L b` comes before `R (L z)`), and
the darts from `R (L z)` on carry items. -/
def m2Wrap : Bool :=
  decide (r.graph.L (r.graph.R (r.m2z d)) ∈ (r.m2White d).1 ∧ r.graph.R (r.graph.L (r.m2z d)) ∈ (r.m2White d).1 ∧
    (r.m2White d).1.idxOf (r.graph.L (r.graph.R (r.m2z d))) < (r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d))) ∧
    r.m2RotItems d ≠ [])

/-- The node for the dual of the string of the items read first (their duals in the reverse order), and the program
with it. -/
def m2RotDual : ℕ × WordProgram :=
  ((pushAll r.program ((r.m2RotItems d).reverse.map fun x => (x.1, !x.2))).1.getD 0,
    (pushAll r.program ((r.m2RotItems d).reverse.map fun x => (x.1, !x.2))).2)

end Record

/-- **The rotation of the content of the white face around `z`** by the letters of the items read first, across the
node of the program for the dual of their string (`Record.rotFace`), when its list of darts starts at `z` or at `L b`
(`m2Wrap`); the record unchanged otherwise. -/
def m2RotStage {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (r : Record) (d : ℕ) : Record :=
  if r.m2Wrap d then
    ({ r with program := (r.m2RotDual d).2 } : Record).rotFace ops (r.m2WhiteIdx d) (r.m2RotDual d).1
      ((r.m2RotDual d).2.word (r.m2RotDual d).1).length
  else r

/-- **The closing of the cups against the old interval** (`dead`): a node of the program for the dual of the string
`y` of the pieces, then the closing at the letter `pos` of the map and then of the content `top` of the face of `ra`,
which takes the closed node as its content, with the closed form. -/
def m2CloseStage (dead : Bool) (top pos y : ℕ) (r : Record) : Record :=
  if dead then
    let fm := (r.forms.find? fun fm => fm.node == top).getD ⟨top, none, none, top⟩
    let n := r.exprs.length
    { r with
      program := r.program ++ [.dual y]
      exprs := r.exprs ++ [.close fm.map pos r.program.length, .close top pos r.program.length]
      faces := r.faces.map fun f => if f.2.2 = top then (f.1, f.2.1, n + 1) else f
      forms := r.forms.map fun g => if g.node = top then ⟨n + 1, fm.right, fm.left, n⟩ else g }
  else r

/-- **The contraction at the dart `d`** (Lemma 14.8 on records), with the operations `ops` of the kit on base-vector
forms for the rotation of a content: the rotation (`m2RotStage`), the contraction with its cups (`m2Core`), then the
closing (`m2CloseStage`). -/
def m2Op {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (r : Record) (d : ℕ) : Option Record :=
  let r₁ := m2RotStage ops r d
  (m2Core r₁ d).map (m2CloseStage (r₁.m2Dead d) (r₁.m2CupTop d) (r₁.m2CloseAt d) (r₁.m2Wy d).2)

end SymPlGH.Paper.Section14Record
