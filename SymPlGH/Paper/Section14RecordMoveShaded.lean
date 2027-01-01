module

public import SymPlGH.Paper.Section14RecordMoveShadedGraft
public import SymPlGH.Paper.Section14RecordNorm

/-!
# The shaded bigon on records (Lemma 14.9(a), proof of Lemma 14.23)

The record operation of the shaded bigon at the dart `d` (`Record.shadedBigon`), composed of the operations of the
proof of Lemma 14.23:

* the darts: `e₁` the dart of the bigon at its left vertex `x`, `e₂` the one at its right vertex `y`; the corner
  `P_x` at `R e₂`, the corner `Q_y` at `R e₁`; the four darts of the two edges go, and the rotation is read on the
  survivors (`ubCode`);
* the trees of `x` and `y` are seen from the corners after their corners in the faces of the bigon's edges
  (`L⁻¹ L⁻¹ P_x`, `L⁻¹ L⁻¹ Q_y`), the corner `P_x` is carried past the stretch `I` of `e₁` (one crossing by its
  string) and the hanging trees of `J I` are removed from the trace, the leaf of `P_x` being replaced by `xgR` and
  that of `Q_y` by `ygR`; the two trees are brought to normal form (`RTree.norm`);
* the two faces across the edges of the bigon and the bigon become one unshaded face (`mergedFace`): its darts are
  those of the first face, then those of the second; the entry of `w₁` gains the items of the graft at `P_x` and the
  sector of `x` in the second face, the entry of `w₂` the items of the graft at `Q_y` and the sector of `y` in the
  first face; its content (`mergedNodes`) is the content of the first face, wrapped in the cup of the string of the
  trees of the left side, juxtaposed with the content of the second face wrapped in the cup of the string of `I`,
  rotated to the reading; each crossing that the normal form removes on a leg that ends nowhere is closed;
* the exponent `q` drops by one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The darts of a shaded bigon -/

namespace DartCode

variable (c : DartCode) (d : ℕ)

/-- The dart of the bigon at its left vertex. -/
def sbE₁ : ℕ := if c.shore.getD d false then c.F d else d

/-- The dart of the bigon at its right vertex. -/
def sbE₂ : ℕ := c.F (c.sbE₁ d)

/-- The corner `Q_y` of the bigon (at the right vertex). -/
def sbQ : ℕ := c.R (c.sbE₁ d)

/-- The corner `P_x` of the bigon (at the left vertex). -/
def sbP : ℕ := c.R (c.sbE₂ d)

/-- The inverse of the rotation (the dart itself where no dart is rotated onto it). -/
def sbLinv (i : ℕ) : ℕ := ((List.range c.count).find? fun j => decide (c.L j = i)).getD i

/-- The name of the corner at a dart. -/
def sbCname (i : ℕ) : ℕ := c.cornerNames.getD i 0

end DartCode

/-! ## Trees -/

mutual
/-- **A tree in place of a corner leaf.** -/
def RTree.sbSubstCorner (k : ℕ) (s : RTree) : RTree → RTree
  | .equality cs => .equality (cs.sbSubstCorner k s)
  | .crossing key p inv t => .crossing key p inv (RTree.sbSubstCorner k s t)
  | .readout key k' p dd => .readout key k' p dd
  | .corner c => if c = k then s else .corner c

/-- A tree in place of a corner leaf of a forest. -/
def RForest.sbSubstCorner (k : ℕ) (s : RTree) : RForest → RForest
  | .nil => .nil
  | .cons t rest => .cons (RTree.sbSubstCorner k s t) (rest.sbSubstCorner k s)
end

mutual
/-- The keys of the crossings on the path from the root to the corner leaf `k`. -/
def RTree.sbPathKeys (k : ℕ) : RTree → List ℕ
  | .equality cs => cs.sbPathKeys k
  | .crossing key _ _ t => if k ∈ t.cornerNames then key :: t.sbPathKeys k else []
  | .readout _ _ _ _ => []
  | .corner _ => []

/-- The keys of the crossings on the path to the corner leaf `k` in a forest. -/
def RForest.sbPathKeys (k : ℕ) : RForest → List ℕ
  | .nil => []
  | .cons t rest => if k ∈ t.cornerNames then t.sbPathKeys k else rest.sbPathKeys k
end


/-- An item of a crossing on the path of a re-rooted tree is the exchanged side of the crossing under the key
`b + key`. -/
def RItem.reroot (b : ℕ) (keys : List ℕ) (it : RItem) : RItem :=
  if it.key ∈ keys then
    match it.side with
    | some s => ⟨b + it.key, some (!s), it.node⟩
    | none => it
  else it

/-- **A vertex tree seen from the corner of the dart `r'`** (its old root corner attached at the old root leg), with
the keys of the crossings on the path. -/
def sbRerootAt (c : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ) : (ℕ × RTree) × List ℕ :=
  if v.1 = r' then (v, [])
  else ((r', v.2.rerootIn b (c.sbCname r') (.corner (c.sbCname v.1))), v.2.sbPathKeys (c.sbCname r'))

/-! ## The program -/

/-- **The node of the string of a list of items** (none for the empty list: no node with the empty string is
written). -/
def stringNode (ws : WordProgram) (l : List (ℕ × Bool)) : Option ℕ × WordProgram := pushAll ws l

/-- The contour of the hanging trees of a stretch. -/
def stretchContour (fs : List (Bool × RTree)) : List (ℕ × Bool) := fs.flatMap fun f => f.2.contour

/-- **The nodes of the strings of the trees of the left side**, one after the other, each with its node. -/
def leftNodes : WordProgram → List (Bool × RTree) → List (Option ℕ) × WordProgram
  | ws, [] => ([], ws)
  | ws, f :: fs =>
    if f.1 then leftNodes ws fs
    else ((stringNode ws f.2.contour).1 :: (leftNodes (stringNode ws f.2.contour).2 fs).1,
      (leftNodes (stringNode ws f.2.contour).2 fs).2)

/-- The number of letters of a list of items. -/
def sbItemsLen (ws : WordProgram) (its : List RItem) : ℕ := (its.map fun it => (ws.word it.node).length).sum

/-! ## The merged face -/



/-- The index of the first face holding a dart. -/
def faceOf (r : Record) (i : ℕ) : ℕ := r.faces.findIdx fun f => decide (i ∈ f.1)

/-- A face listed to end at a dart: its darts and entries rotated, its content, and the number of letters by which
its reading is rotated. -/
def endAt (ws : WordProgram) (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) :
    List ℕ × List (List RItem) × ℕ × ℕ :=
  (f.1.rotate (f.1.idxOf i + 1), f.2.1.rotate (f.1.idxOf i + 1), f.2.2,
    sbItemsLen ws ((f.2.1.drop (f.1.idxOf i + 1)).reverse.flatten))

/-- The items of the stretch on an edge, in contour order. -/
def stretchItemsOf (fs : List (Bool × RTree)) : List RItem := fs.flatMap fun f => f.2.ritems

/-- **The content nodes of the merged face**, written at the address `n`: the content `c₁` of the first face
rotated by `k₁` letters to `a₁ I` and wrapped in the cup of the string `pL` of the left trees (`lL` letters), the
content `c₂` of the second face rotated by `k₂` letters to `b₂ A₂ J` and wrapped in the cup of the string `pI` of `I`
(`lI` letters), the second juxtaposed with the first and rotated by `m` letters to the reading. -/
def mergedNodes (n c₁ k₁ c₂ k₂ : ℕ) (pL pI : Option ℕ) (lL lI m : ℕ) : List ENode :=
  [.rotate c₁ k₁] ++
  (match pL with
    | some p => [.placeCup p n 0, .rotate (n + 1) lL]
    | none => [.rotate n 0, .rotate (n + 1) 0]) ++
  [.rotate c₂ k₂] ++
  (match pI with
    | some p => [.placeCup p (n + 3) 0, .rotate (n + 4) lI]
    | none => [.rotate (n + 3) 0, .rotate (n + 4) 0]) ++
  [.juxt (n + 5) (n + 2), .rotate (n + 6) m]

/-- **The closings of the removed crossings** in the reading `its` of the merged face, the content being the node `a`
at the address `n`: each removed crossing (key, node) closes its two sides, which stand next to each other. Returns
the nodes, the reading without the removed items, and the address of the last node. -/
def stubCloses (ws : WordProgram) : List (ℕ × ℕ × Bool) → List RItem → ℕ → ℕ → List ENode × List RItem × ℕ
  | [], its, a, _ => ([], its, a)
  | (key, p, _) :: rest, its, a, n =>
    let i := sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key))
    let its' := its.filter fun it => decide (it.key ≠ key)
    let rec' := stubCloses ws rest its' n (n + 1)
    (.close a i p :: rec'.1, rec'.2.1, rec'.2.2)

/-- The keys below which all keys of a record lie. -/
def Record.sbKeyBound (r : Record) : ℕ := ((r.trees.flatMap RTree.keys) ++ (r.allItems.map RItem.key)).foldr max 0 + 1

/-- The face with the darts renumbered. -/
def renumberFace (keep : ℕ → Bool) (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
  (f.1.map (rankBelow keep), f.2.1, f.2.2)

/-- **The parts of the shaded bigon at the dart `d`**: the two vertex trees re-rooted (with the keys of their
paths), the stretches `I` and `J`, the program with the strings of `I`, of the trees of the left side and of all of
them together, the two grafts, and the normal forms of the two new trees with their steps. -/
structure SBParts where
  ix : ℕ
  iy : ℕ
  vx : (ℕ × RTree) × List ℕ
  vy : (ℕ × RTree) × List ℕ
  I : List (Bool × RTree)
  J : List (Bool × RTree)
  sI : Option ℕ × WordProgram
  sL : List (Option ℕ) × WordProgram
  sLL : Option ℕ × WordProgram
  xg : RTree
  yg : RTree
  nx : RTree × (WordProgram × ℕ) × List NormStep
  ny : RTree × (WordProgram × ℕ) × List NormStep

/-- The parts of the shaded bigon. -/
def Record.sbParts (r : Record) (d : ℕ) : SBParts :=
  let c := r.graph
  let b := r.sbKeyBound
  let ix := r.vertexTrees.findIdx fun v => decide (c.SameCycle c.L v.1 (c.sbE₁ d))
  let iy := r.vertexTrees.findIdx fun v => decide (c.SameCycle c.L v.1 (c.sbE₂ d))
  let vx := sbRerootAt c b (r.vertexTrees.getD ix (0, .equality .nil)) (c.sbLinv (c.sbLinv (c.sbP d)))
  let vy := sbRerootAt c b (r.vertexTrees.getD iy (0, .equality .nil)) (c.sbLinv (c.sbLinv (c.sbQ d)))
  let I := (r.stretches.lookup (c.sbE₁ d)).getD []
  let J := (r.stretches.lookup (c.sbE₂ d)).getD []
  let sI := stringNode r.program (stretchContour I)
  let sL := leftNodes sI.2 (J ++ I)
  let sLL := stringNode sL.2 (sL.1.filterMap id |>.map fun p => (p, false))
  let xg := xgR (2 * b) sI.1 (J ++ I)
  let yg := ygR (J ++ I) ((List.range sL.1.length).map fun i => 2 * b + 1 + i) sL.1
  let nx := (RTree.sbSubstCorner (c.sbCname (c.sbP d)) xg vx.1.2).norm (sLL.2, 2 * b + 1 + sL.1.length)
  let ny := (RTree.sbSubstCorner (c.sbCname (c.sbQ d)) yg vy.1.2).norm nx.2.1
  ⟨ix, iy, vx, vy, I, J, sI, sL, sLL, xg, yg, nx, ny⟩

/-- The steps of the normal forms of the shaded bigon. -/
def SBParts.steps (p : SBParts) : List NormStep := p.nx.2.2 ++ p.ny.2.2

/-- **The shaded bigon on a record at the dart `d`** (Lemma 14.9(a)). -/
def Record.shadedBigon (r : Record) (d : ℕ) : Option Record :=
  let c := r.graph
  let pt := r.sbParts d
  let P := c.sbP d
  let Q := c.sbQ d
  let b := r.sbKeyBound
  let keep := ubKeep c d
  let ws := pt.ny.2.1.1
  let steps := pt.steps
  let rr : RItem → RItem := fun it => (it.reroot b pt.vy.2).reroot b pt.vx.2
  let fi : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ :=
    fun f => (f.1, f.2.1.map fun e => NormStep.applyAll steps (e.map rr), f.2.2)
  let i₁ := faceOf r Q
  let i₂ := faceOf r P
  let g₁ := endAt r.program (r.faces.getD i₁ ([], [], 0)) Q
  let g₂ := endAt r.program (r.faces.getD i₂ ([], [], 0)) P
  let en₁ := g₁.2.1
  let en₂ := g₂.2.1
  let e₁' := (en₁.headD [] ++ pt.xg.ritems ++ (en₂.getLastD []).drop (stretchItemsOf pt.J).length) ::
    (en₁.drop 1).dropLast
  let e₂' := (en₂.headD [] ++ pt.yg.ritems ++ (en₁.getLastD []).drop (stretchItemsOf pt.I).length) ::
    (en₂.drop 1).dropLast
  let mdarts := g₁.1.dropLast ++ g₂.1.dropLast
  let ments := (e₁' ++ e₂').map fun e => NormStep.applyAll steps (e.map rr)
  let n := r.exprs.length
  let lI := itemsString r.program (stretchContour pt.I) |>.length
  let mnodes := mergedNodes n g₁.2.2.1 (g₁.2.2.2 + sbItemsLen r.program (stretchItemsOf pt.I))
    g₂.2.2.1 (g₂.2.2.2 + sbItemsLen r.program (stretchItemsOf pt.J)) pt.sLL.1 pt.sI.1
    (itemsString r.program (stretchContour ((pt.J ++ pt.I).filter fun f => !f.1))).length lI
    (lI + sbItemsLen r.program ((en₂.getLastD []).drop (stretchItemsOf pt.J).length))
  let reading := Record.faceReading (mdarts, (e₁' ++ e₂').map fun e => e.map rr, 0)
  let cl := stubCloses ws (NormStep.stubs steps) reading (n + 7) (n + 8)
  let ments' := ments.map fun e => e.filter fun it => decide (it.key ∉ (NormStep.stubs steps).map Prod.fst)
  let merged := renumberFace keep (mdarts, ments', cl.2.2)
  let others := ((List.range r.faces.length).filter fun i => decide (i ≠ i₁ ∧ i ≠ i₂)).map fun i =>
    renumberFace keep (fi (r.faces.getD i ([], [], 0)))
  some { graph := ubCode c d
         vertexTrees := (r.vertexTrees.set pt.ix (pt.vx.1.1, pt.nx.1)).set pt.iy (pt.vy.1.1, pt.ny.1) |>.map
           fun v => (rankBelow keep v.1, v.2)
         stretches := (r.stretches.filter fun s => keep s.1).map fun s => (rankBelow keep s.1, s.2)
         faces := if i₁ = 0 ∨ i₂ = 0 then merged :: others else others ++ [merged]
         program := ws
         exprs := r.exprs ++ mnodes ++ cl.1
         forms := r.forms
         q := r.q - 1 }

end SymPlGH.Paper.Section14Record
