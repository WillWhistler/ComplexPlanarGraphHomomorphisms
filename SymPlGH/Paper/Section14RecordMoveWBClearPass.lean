module

public import SymPlGH.Paper.Section14RecordMoveM2Op
public import SymPlGH.Paper.Section14RecordMoveWBClearRotate

/-!
# A deleted corner passed across the stretch after it, on records (proof of Theorem 14.10, `Clearing`)

On the open state the black corner `k` of a vertex passes across the fringes of the edge `L k` after it
(`OState.passAtNext`): the fringes move to the end of the edge `R k`, renamed; the chain above the leaf of `k` gains
the strip by the dual of their string; the old legs of the fringes end the white corner `L k`, the strip legs start
the white corner `L⁻¹ k`, and the cup joining the renamed legs to the strip legs is inserted where they are read.

On the record (`Record.passRec`), with the stretch `F` of the edge of `L k`:

* the crossing directly above the corner leaf of `k` gets the dual of the string of `F` (written piece by piece,
  `writePieces`) as its innermost part (`passCrossing`), or the corner leaf a new crossing by it when there is none;
* the trees of `F` move to the end of the stretch of `R k` (their keys kept);
* the dart `R (L k)` loses the items of `F` at the start of its entry, whose legs now end the near side of the
  crossing; the dart `k` reads, after the items of its stretch, the items of `F` before the far side of the crossing
  (for a new crossing its near side ends the dart `L (L k)` and its far side follows the items of `F`);
* the content of the face of `k` gets the cup of the string of `F` placed where the items of `F` start, as the nested
  cups of its pieces (`cupChain`), and so does the map of its base-vector form.

When `F` is empty the record is kept.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

mutual
/-- **A corner leaf replaced** by a tree. -/
def RTree.substCorner (cn : ℕ) (new : RTree) : RTree → RTree
  | .equality cs => .equality (RForest.substCorner cn new cs)
  | .crossing key p inv c => .crossing key p inv (RTree.substCorner cn new c)
  | .readout key k p dd => .readout key k p dd
  | .corner c => if c = cn then new else .corner c

/-- A corner leaf of a forest replaced by a tree. -/
def RForest.substCorner (cn : ℕ) (new : RTree) : RForest → RForest
  | .nil => .nil
  | .cons t rest => .cons (RTree.substCorner cn new t) (RForest.substCorner cn new rest)
end

/-- The tree is the corner leaf `cn`. -/
def RTree.isCornerOf (cn : ℕ) : RTree → Bool
  | .corner c => c == cn
  | _ => false

mutual
/-- **The crossing directly above a corner leaf**: its key, node and passage, when there is one. -/
def RTree.cornerCrossing (cn : ℕ) : RTree → Option (ℕ × ℕ × Bool)
  | .equality cs => cs.cornerCrossing cn
  | .crossing key p inv c => if c.isCornerOf cn then some (key, p, inv) else c.cornerCrossing cn
  | .readout _ _ _ _ => none
  | .corner _ => none

/-- The crossing directly above a corner leaf of a forest. -/
def RForest.cornerCrossing (cn : ℕ) : RForest → Option (ℕ × ℕ × Bool)
  | .nil => none
  | .cons t rest => (t.cornerCrossing cn).or (rest.cornerCrossing cn)
end

mutual
/-- **The node of the crossing with the key `κ` replaced.** -/
def RTree.setNode (κ p' : ℕ) : RTree → RTree
  | .equality cs => .equality (cs.setNode κ p')
  | .crossing key p inv c => .crossing key (if key = κ then p' else p) inv (c.setNode κ p')
  | .readout key k p dd => .readout key k p dd
  | .corner c => .corner c

/-- The node of the crossing with the key `κ` replaced, in a forest. -/
def RForest.setNode (κ p' : ℕ) : RForest → RForest
  | .nil => .nil
  | .cons t rest => .cons (t.setNode κ p') (rest.setNode κ p')
end

/-- **The crossing of the pass** at the corner `cn`: the crossing already above the corner (its key, its node
extended by the dual of the string `Y` innermost), or a new crossing with the key `K'` by the dual of `Y`. Returns the
program, the key, the node and whether the crossing is new. -/
def passCrossing (ws : WordProgram) (Y K' : ℕ) : Option (ℕ × ℕ × Bool) → WordProgram × ℕ × ℕ × Bool
  | none => (ws, K', Y, true)
  | some (κ, p, true) => (ws ++ [.cat p Y], κ, ws.length, false)
  | some (κ, p, false) => (ws ++ [.dual Y, .cat ws.length p], κ, ws.length + 1, false)

/-- **The items of a dart after the pass at `k`**, the crossing of the pass with the key `κ` and the node `p'`: every
side of `κ` reads `p'`; `a = R (L k)` loses the `nF` items of the moved stretch at its start; for a new crossing,
`b = L (L k)` ends with its near side; `k` reads, after the `nR` items of its stretch, the moved items `moved`, then
(for a new crossing) its far side. -/
def passEntry (old : ℕ → List RItem) (k a b : ℕ) (nR nF : ℕ) (moved : List RItem) (κ p' : ℕ) (fresh : Bool)
    (i : ℕ) : List RItem :=
  let rel : RItem → RItem := fun it => if it.key = κ ∧ it.side.isSome then ⟨it.key, it.side, p'⟩ else it
  let o := (old i).map rel
  let far : List RItem := if fresh then [⟨κ, some true, p'⟩] else []
  let base := if i = k then o.take nR ++ moved ++ far ++ o.drop nR else o
  let base' := if fresh ∧ i = b then base ++ [⟨κ, some false, p'⟩] else base
  if i = a then base'.drop nF else base'

/-- **The stretches after the trees of the stretch of `src` move to the end of the stretch of `dst`**: the stretch of
every edge keeps its dart, the stretch of `src` is emptied, and `dst` gets a stretch when it had none. -/
def moveStretch (stretches : List (ℕ × List (Bool × RTree))) (src dst : ℕ) : List (ℕ × List (Bool × RTree)) :=
  stretches.map (fun s => (s.1, if s.1 = src then [] else s.2 ++
      if s.1 = dst then (stretches.lookup src).getD [] else [])) ++
    if dst ∈ stretches.map Prod.fst then [] else [(dst, (stretches.lookup src).getD [])]

/-- **The pass of the deleted corner at the dart `k`** across the stretch of `L k`, on records (kept when that
stretch is empty). -/
def Record.passRec (r : Record) (k : ℕ) : Record :=
  let g := r.graph
  let lk := g.L k
  let a := g.R lk
  let b := g.L lk
  let Fz := r.stretchOf lk
  if Fz = [] then r else
  let wy := writePieces r.program (intervalPieces Fz)
  let cn := g.cornerNames.getD k 0
  let found := (r.vertexTrees.map fun v => v.2.cornerCrossing cn).findSome? id
  let pc := passCrossing wy.1 wy.2 r.keyBound found
  let ws := pc.1
  let κ := pc.2.1
  let p' := pc.2.2.1
  let fresh := pc.2.2.2
  let tree (t : RTree) : RTree :=
    if fresh then RTree.substCorner cn (.crossing κ p' true (.corner cn)) t else t.setNode κ p'
  let moved := intervalItems Fz
  let nR := (r.stretchItems (g.R k)).length
  let nF := moved.length
  let E (f : List ℕ × List (List RItem) × ℕ) := fun i => passEntry (faceItems f) k a b nR nF moved κ p' fresh i
  let cupFace := (r.faces.find? fun f => decide (k ∈ f.1)).getD ([], [], 0)
  let pos := itemLetters ws ((cupFace.1.drop (cupFace.1.idxOf k + 1)).reverse.flatMap (E cupFace)) +
    itemLetters ws ((faceItems cupFace k).take nR)
  let pn := pieceNodes r.program (intervalPieces Fz)
  let form := (r.forms.find? fun fm => fm.node == cupFace.2.2).getD ⟨cupFace.2.2, none, none, cupFace.2.2⟩
  let n₀ := r.exprs.length
  let n₁ := n₀ + pn.length
  { graph := g
    vertexTrees := r.vertexTrees.map fun v => (v.1, tree v.2)
    stretches := moveStretch r.stretches lk (g.R k)
    faces := r.faces.map fun f =>
      (f.1, f.1.map (E f), if k ∈ f.1 then cupChainTop pn f.2.2 n₀ else f.2.2)
    program := ws
    exprs := r.exprs ++ cupChain ws pn cupFace.2.2 pos n₀ ++ cupChain ws pn form.map pos n₁
    forms := r.forms.filter (fun fm => fm.node ≠ cupFace.2.2) ++
      [⟨cupChainTop pn cupFace.2.2 n₀, form.right, form.left, cupChainTop pn form.map n₁⟩]
    q := r.q }

end SymPlGH.Paper.Section14Record
