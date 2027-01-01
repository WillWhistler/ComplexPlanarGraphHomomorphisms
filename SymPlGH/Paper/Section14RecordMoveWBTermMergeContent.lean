module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRot
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeRoot
public import SymPlGH.Paper.Section14RecordMoveShadedString

/-!
# The unshaded bigon on records: the content of the merged face (Theorem 14.10, `The diagram`)

The face beyond the stem of the deleted `P` reads `U S V`: the items `U` up to the end of the stretch on the edge of
the dart of `P`, the far side `S` of the crossing of `P` (absent when `P` is bare), and the rest `V`. The disk reads
the near side `a` of the root crossing of the visit and the near side `c` of the crossing of `P`, in some order. The
merged face reads `U a V`, and its content is written in five steps, each with the nodes of the map of its stored
form (proof of Lemma 14.23, `Boxes`):

* the content beyond is rotated by the letters of `U S`, to `V U S`, across one node of the program for the dual of
  the string of `U S` (`Record.rotBy`, written by `pushAll`);
* the content of the disk is rotated to `c a`, in the same way;
* the two are juxtaposed (`V U S c a`), with the gathering map of the kit on the base vectors of the two forms
  (`Record.mgJuxt`), the letters of the bank wires written to the program;
* `S` is closed against `c` (`Record.mgClose`, across the string of the crossing of `P`, a dual written for the
  inverse passage), leaving `V U a`;
* the result is rotated by the letters of `V` to `U a V`.

`Record.mgContent` writes the five steps; `Record.mergeOp` is the merge with this content (`Record.mgBase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace Record

variable (r : Record)

/-- The orientation of the crossing of an item in the trees. -/
def itemInv (it : RItem) : Bool := (r.rtrees.map (RTree.invOf it.key)).reduceOption.headD false

/-- **The node of the program of an item, with the orientation of its side** (as `Record.itemOf`). -/
def itemPair (it : RItem) : ℕ × Bool :=
  (it.node, match it.side with
    | some false => !(r.itemInv it)
    | some true => r.itemInv it
    | none => false)

/-- The items of the program, read backwards and each turned: their string is the dual of the string of the items. -/
def dualPairs (l : List (ℕ × Bool)) : List (ℕ × Bool) := l.reverse.map fun x => (x.1, !x.2)

/-- **The content of the face `fi` rotated by the letters of the items `l`**, in one rotation across a node of the
program written for the dual of their string (none when `l` is empty). -/
def rotBy (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) (l : List (ℕ × Bool)) : Record :=
  match pushAll r.program (dualPairs l) with
  | (some p, ws) => ({ r with program := ws }).rotFace ops fi p (itemsString r.program l).length
  | (none, _) => r

/-! ## The parts of the two faces -/

variable (i : ℕ)

/-- The face beyond the stem of the deleted `P`. -/
def mgFB : List ℕ × List (List RItem) × ℕ := r.faces.getD (r.faceIdx (r.graph.mgKz i)) ([], [], 0)

/-- The position of the dart of the deleted `P` in the face beyond. -/
def mgJ : ℕ := (r.mgFB i).1.idxOf (r.graph.mgKz i)

/-- The entry of the dart of the deleted `P`. -/
def mgEntry : List RItem := (r.mgFB i).2.1.getD (r.mgJ i) []

/-- The number of items of the stretch on the edge of the dart of the deleted `P`. -/
def mgN₀ : ℕ := (r.stretchItems (r.graph.R (r.graph.mgKz i))).length

/-- The key of the crossing of the deleted `P` (when there is one). -/
def mgPKey (vis : Bool) : Option ℕ := (r.mgTreeX i).pKey (r.mgRoot i vis).isSome (r.mgKzN i)

/-- The deleted `P` has its one crossing. -/
def mgHasP (vis : Bool) : Bool := (r.mgPKey i vis).isSome

/-- **The part `U` of the reading beyond**: the entries after that of `P`, then the stretch. -/
def mgU : List RItem := ((r.mgFB i).2.1.drop (r.mgJ i + 1)).reverse.flatten ++ (r.mgEntry i).take (r.mgN₀ i)

/-- **The part `S` of the reading beyond**: the far side of the crossing of `P`. -/
def mgS (vis : Bool) : List RItem := ((r.mgEntry i).drop (r.mgN₀ i)).take (if r.mgHasP i vis then 1 else 0)

/-- **The part `V` of the reading beyond**: the rest of the entry of `P`, then the entries before it. -/
def mgV (vis : Bool) : List RItem :=
  ((r.mgEntry i).drop (r.mgN₀ i)).drop (if r.mgHasP i vis then 1 else 0) ++
    ((r.mgFB i).2.1.take (r.mgJ i)).reverse.flatten

/-- The disk. -/
def mgFD : List ℕ × List (List RItem) × ℕ := r.faces.getD (r.faceIdx i) ([], [], 0)

/-- **The items of the disk before the near side of the crossing of `P`** (none when `P` is bare). -/
def mgDiskPre (vis : Bool) : List RItem :=
  match r.mgPKey i vis with
  | some κ => (Record.faceReading (r.mgFD i)).takeWhile fun it => decide (it.key ≠ κ)
  | none => []

end Record

/-! ## The juxtaposition and the closing -/

/-- The letter nodes of the program for a list of wires. -/
def mgWireNodes (K : RecordKit) (ws : List ℕ) : List (WordNode ℕ ℕ) :=
  ws.map fun b => .letter (K.wire b).1 (K.wire b).2

/-- The wires of two optional sides, the right one first. -/
def optWires (R L : Option ℕ) : List ℕ := R.toList ++ L.toList

namespace Record

variable (r : Record)

/-- **The juxtaposition of the content of the face `fB` with that of the face `fD`**, with their stored forms: the
letters of the bank wires of the new form and of the two old ones are written to the program, then the gathering
map of the kit on them, then `juxtNodes`; the content of `fB` becomes the juxtaposition, with the new form, and the
form of the content of `fD` is dropped. -/
def mgJuxt (ops : KitFormOps K Kt letters bank Gen) (fB fD : ℕ) : Record :=
  match r.formOfNode (r.contentOf fB), r.formOfNode (r.contentOf fD) with
  | some f₁, some f₂ =>
    let R := ops.gatherR f₁.right f₁.left f₂.right f₂.left
    let L := ops.gatherL f₁.right f₁.left f₂.right f₂.left
    let src := optWires R L
    let tgt := optWires f₁.right f₁.left ++ optWires f₂.right f₂.left
    let n₀ := r.program.length
    let g := r.exprs.length
    let r₁ : Record := { r with program := r.program ++ mgWireNodes K (src ++ tgt) }
    let r₂ := r₁.pushExprs ([.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range src.length).map (n₀ + ·)) ((List.range tgt.length).map (n₀ + src.length + ·))] ++
      juxtNodes (g + 1) f₁ f₂ g (ops.gatherConst f₁.right f₁.left f₂.right f₂.left))
    { r₂ with
      faces := r₂.faces.modify fB fun f => (f.1, f.2.1, g + 4)
      forms := (r₂.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
        if h.node = f₁.node then ⟨g + 4, R, L, g + 3⟩ else h }
  | _, _ => r

/-- **The closing of the content of the face `fi` at the letter `pos`** against the string of the crossing of the
node `p` (the dual of its node written for the inverse passage), with its stored form. -/
def mgClose (fi pos p : ℕ) (inv : Bool) : Record :=
  let r₀ : Record := if inv then { r with program := r.program ++ [.dual p] } else r
  let p₀ := if inv then r.program.length else p
  match r₀.formOfNode (r₀.contentOf fi) with
  | some fm =>
    ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi (r₀.exprs.length + 1)).setForm
      fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩
  | none => r₀

/-! ## The content of the merged face -/

variable (i : ℕ)

/-- **The content of the merged face** (the five steps), the faces still listed as before the merge. -/
def mgContent (vis : Bool) (ops : KitFormOps K Kt letters bank Gen) : Record :=
  let fB := r.faceIdx (r.graph.mgKz i)
  let fD := r.faceIdx i
  let r₁ := r.rotBy ops fB ((r.mgU i ++ r.mgS i vis).map r.itemPair)
  let r₂ := r₁.rotBy ops fD ((r.mgDiskPre i vis).map r.itemPair)
  let r₃ := r₂.mgJuxt ops fB fD
  let r₄ := match r.mgS i vis with
    | [it] => r₃.mgClose fB (itemsString r.program ((r.mgV i vis ++ r.mgU i).map r.itemPair)).length it.node
        (r.itemInv it)
    | _ => r₃
  r₄.rotBy ops fB ((r.mgV i vis).map r.itemPair)

/-- **The merge on records** at the dart `i` of the bigon: the content of the merged face written, then the dart code
`wbCode`, the trees without the chains of the deleted corners, the disk removed and the entry beyond merged
(`Record.mgBase`, at the root crossing of the visit when it reached the vertex, `vis`). -/
def mergeOp (vis : Bool) (ops : KitFormOps K Kt letters bank Gen) : Record :=
  (r.mgContent i vis ops).mgBase i (r.mgRoot i vis)

end Record

end SymPlGH.Paper.Section14Record
