module

public import SymPlGH.Paper.Section14RecordMoveShadedLeaf
public import SymPlGH.Paper.Section14RecordKitFormClose
public import SymPlGH.Paper.Section14RecordFormsRotate

/-!
# The shaded doubled leaf on records: the operation (Lemma 14.9(b), Lemma 14.22, proof of Lemma 14.23)

The record operation of the shaded doubled leaf at the dart `d` of the leaf `u` (`shadedLeafOp`), with the forms of
the new contents written by the operations of the kit on base-vector forms (`KitFormOps`):

* the face `W` across the two edges of the leaf, listed to end at `L d`, reads `A S_u B S_h ρ`: the items `A` of the
  stretch on the edge of `L d`, the white corner `S_u` of `u`, the items `B` of the stretch on the edge of `d`, the
  white corner `S_h` of the hub, and the rest `ρ`; the block `S_u B` is read by the first entries `V` of the contour of
  the closed tree of `u`;
* the content of `W` is rotated to `V S_h ρ A` (`slRotItems`, item by item, each across the dual of its string);
* the box of the closed tree (Lemma 14.22) is written (`slBoxStep`): the base vector of the displacement wire `N`,
  the map `φ_ψ` seen from the face, its fixed scalar, the map applied to the base vector, with its form; the
  crossings that the normal form removed on legs that end nowhere are given back as cups (`slCupChain`), so that
  the box reads `C^∨ V^∨` for the contour `V C` of the closed tree before its normal form; before the cups the box is
  composed with the identity on the strings of the entries of the contour without those crossings (`slRegroup`), so
  that it has one item for each entry of the contour;
* for the closed tree of the leaf the box with its cups is regrouped once more, so that the part `C^∨` reads the
  entries of the strings of the stretches and of the trees of the left side as the face after the move reads them
  (`slRegroupOut`);
* the box is juxtaposed with the content (`slJuxtStep`, by the gathering map of the kit), the result is rotated by
  `V`, and `V` is closed against `V^∨` item by item (`slCloseItems`): the content reads `S_h ρ A C^∨`;
* in the final digon the hub's closed tree is boxed in the same way and the whole string is closed; otherwise the
  content is rotated by `S_h` to the reading of the face after the move, `ρ A C^∨ S_h`, and the sides of the
  crossings that the normal form of the hub's tree removed are closed in the reading before the normal form
  (`slStubCloses`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Strings of lists of items -/

/-- The list of items read backwards, each against its node: its string is the dual of the string of the list. -/
def dualList (l : List (ℕ × Bool)) : List (ℕ × Bool) := l.reverse.map fun x => (x.1, !x.2)

/-- **An item of a reading as a node of the program and a passage**: the near side of a crossing reads the dual of
the string of the crossing, its far side that string, a readout leaf its node. -/
def Record.slItemFlag (r : Record) (it : RItem) : ℕ × Bool :=
  let inv := ((r.rtrees.map (RTree.invOf it.key)).reduceOption.headD false)
  match it.side with
  | some false => (it.node, !inv)
  | some true => (it.node, inv)
  | none => (it.node, false)

/-- The letters of a list of nodes with passages. -/
def slLetters (ws : WordProgram) (l : List (ℕ × Bool)) : ℕ := (itemsString ws l).length

/-- A node whose string is the near side of a crossing by the node `p` (its node, or its dual written first). -/
def slNearNode (ws : WordProgram) (p : ℕ) (inv : Bool) : ℕ × WordProgram :=
  if inv then (p, ws) else (ws.length, ws ++ [.dual p])

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A rotation of a node with its form by the letters of one item** `x` (a node with a passage): the node of the
dual of its string (the node, or its dual written first, `slNearNode`), then the nodes of the rotation
(`rotateNodes`). -/
def slRotItem (ops : KitFormOps K Kt letters bank Gen) (x : ℕ × Bool) (rf : Record × BVForm) : Record × BVForm :=
  let q := slNearNode rf.1.program x.1 x.2
  let r₁ : Record := { rf.1 with program := q.2 }
  (r₁.pushExprs (rotateNodes ops r₁ rf.2 q.1 (r₁.program.word q.1).length), rotateForm ops r₁ rf.2 q.1)

/-- **A rotation of a node with its form by the letters of a list of items**, one item after the other. -/
def slRotItems (ops : KitFormOps K Kt letters bank Gen) : List (ℕ × Bool) → Record × BVForm → Record × BVForm
  | [], rf => rf
  | x :: xs, rf => slRotItems ops xs (slRotItem ops x rf)

/-- **The closing of the string of a list of items against its dual**, item by item from the inside: the content
reads, from the letter `i₀` on, the dual of the string of `x :: xs` and then that string; the innermost pair (`x`
against its dual) starts after the letters of `xs`. -/
def slCloseItems (i₀ : ℕ) : List (ℕ × Bool) → Record × BVForm → Record × BVForm
  | [], rf => rf
  | x :: xs, rf =>
    let q := slNearNode rf.1.program x.1 x.2
    slCloseItems i₀ xs (closeStep (i₀ + slLetters rf.1.program xs) q.1 ({ rf.1 with program := q.2 }, rf.2))

/-- The letter nodes of a list of wires. -/
def slWireNodes (K : RecordKit) (ws : List ℕ) : List (WordNode ℕ ℕ) :=
  ws.map fun b => .letter (K.wire b).1 (K.wire b).2

/-- The wires of two optional sides, the right one first. -/
def slOptWires (R L : Option ℕ) : List ℕ := R.toList ++ L.toList

/-- **The juxtaposition of the node of a form with the node of the form `f₂`**: the letters of the bank wires of
the new form and of the two old ones are written to the program, then the gathering map of the kit on them, then
`juxtNodes`; the juxtaposition has the form `⟨g + 4, R, L, g + 3⟩`. -/
def slJuxtStep (ops : KitFormOps K Kt letters bank Gen) (f₂ : BVForm) (rf : Record × BVForm) : Record × BVForm :=
  let r := rf.1
  let f₁ := rf.2
  let R := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  let L := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  let src := slOptWires R L
  let tgt := slOptWires f₁.right f₁.left ++ slOptWires f₂.right f₂.left
  let n₀ := r.program.length
  let g := r.exprs.length
  let r₁ : Record := { r with program := r.program ++ slWireNodes K (src ++ tgt) }
  (r₁.pushExprs ([.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range src.length).map (n₀ + ·)) ((List.range tgt.length).map (n₀ + src.length + ·))] ++
      juxtNodes (g + 1) f₁ f₂ g (ops.gatherConst f₁.right f₁.left f₂.right f₂.left)),
    ⟨g + 4, R, L, g + 3⟩)

/-- **The box of a closed tree** of the side `s` on the displacement wire `N` (Lemma 14.22): the letter of `N` is
written to the program; the base vector of `N`, the map `φ_ψ` of the tree, its fixed scalar `scale N`, and the map
applied to the base vector; the form of the box is the box itself, read as the scaled map applied to the base vector
of `N` on the side `s`. -/
def slBoxStep (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ)
    (r : Record) : Record × BVForm :=
  let pw := r.program.length
  let r₁ : Record := { r with program := r.program ++ [.letter (K.wire N).1 (K.wire N).2] }
  let n := r.exprs.length
  (r₁.pushExprs [.fixed (ops.baseTag N) [] [pw], .detached t N, .scalar (scale N) (n + 1), .apply (n + 2) n],
    ⟨n + 3, if s then some N else none, if s then none else some N, n + 2⟩)

/-- **The box of a closed tree with no legs**, whose normal form is the equality tensor with no further leg: the
number `1` on the empty string times the fixed scalar `n` of the kit, with its form on no wires, whose map is a
second copy of the same number. -/
def slUnitBox (ops : KitFormOps K Kt letters bank Gen) (r : Record) : Record × BVForm :=
  let n := r.exprs.length
  (r.pushExprs [.fixed ops.unitTag [] [], .scalar ops.qConst n, .fixed ops.unitTag [] [], .scalar ops.qConst (n + 2)],
    ⟨n + 3, none, none, n + 1⟩)

/-- **The box of a closed tree** of the side `s` on the wire `N`: the number `n` when its normal form has no legs,
otherwise `slBoxStep`. -/
def slBoxOf (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t : RTree) (N : ℕ)
    (r : Record) : Record × BVForm :=
  if t.isEmptyEquality then slUnitBox ops r else slBoxStep ops scale s t N r

end Steps

/-! ## The crossings removed by the normal form -/

/-- **The cups of the removed crossings of a closed tree**, on its box: the crossings `stubs` (key, node, passage)
of the tree `t₀` before its normal form, with the strings of `ws`, each with the number of letters of the contour of
`t₀` after its far side and its node; the latest far side first. -/
def slStubCups (ws : WordProgram) (t₀ : RTree) (stubs : List (ℕ × ℕ × Bool)) : List (ℕ × ℕ × ℕ × Bool) :=
  let its := t₀.ritems
  let pos : ℕ → ℕ := fun k => its.findIdx fun it => decide (it.key = k ∧ it.side = some true)
  let mine := stubs.filter fun x => decide (x.1 ∈ t₀.keys)
  (mine.mergeSort fun a b => decide (pos b.1 ≤ pos a.1)).map fun x =>
    (pos x.1, slLetters ws (t₀.contour.drop (pos x.1 + 1)), x.2.1, x.2.2)

/-- **Placing the cups of the removed crossings** on a box with its form. -/
def slCupChain (ws : WordProgram) : List (ℕ × ℕ × ℕ × Bool) → Record × BVForm → Record × BVForm
  | [], rf => rf
  | (_, k, p, inv) :: rest, rf =>
    let q := slNearNode rf.1.program p inv
    slCupChain ws rest (cupAtStep k q.1 ({ rf.1 with program := q.2 }, rf.2))

/-! ## The items of the box, one for each entry of the contour -/

/-- The nodes whose strings are the duals of the strings of a list of nodes with passages (`slNearNode`, one after
the other), with the program that holds them. -/
def slRegroupNodes : WordProgram → List (ℕ × Bool) → List ℕ × WordProgram
  | ws, [] => ([], ws)
  | ws, x :: xs =>
    let q := slNearNode ws x.1 x.2
    (q.1 :: (slRegroupNodes q.2 xs).1, (slRegroupNodes q.2 xs).2)

/-- **The identity on the strings of a list of nodes**, written from the address `g`: the identity of each node, the
first tensored with the identity of the rest; its root is the last node written. -/
def slIdents (g : ℕ) : List ℕ → List ENode
  | [] => []
  | [q] => [.ident q]
  | q :: q' :: qs => .ident q :: (slIdents (g + 1) (q' :: qs) ++
      [.mtensor g (g + (slIdents (g + 1) (q' :: qs)).length)])

/-- **The items of a box regrouped along a list of entries** `cs` (nodes with passages): the map and the node of the
form are composed with the identity on the duals of the strings of the entries (two copies, one for each), so that
the box has one item for each entry; nothing is done for no entries. -/
def slRegroup (cs : List (ℕ × Bool)) (rf : Record × BVForm) : Record × BVForm :=
  if cs = [] then rf else
  let nq := slRegroupNodes rf.1.program cs
  let r₁ : Record := { rf.1 with program := nq.2 }
  let g := r₁.exprs.length
  let n₁ := (slIdents g nq.1).length
  let n₂ := (slIdents (g + n₁) nq.1).length
  (r₁.pushExprs (slIdents g nq.1 ++ slIdents (g + n₁) nq.1 ++
      [.mcomp rf.2.map (g + n₁ - 1), .mcomp rf.2.node (g + n₁ + n₂ - 1)]),
    ⟨g + n₁ + n₂ + 1, rf.2.right, rf.2.left, g + n₁ + n₂⟩)

/-- **The nodes of the regrouped box for the first `k` entries** of the contour (listed backwards in `cs`), each read
forwards: the strings of the entries themselves. -/
def slRegroupV (ws : WordProgram) (cs : List (ℕ × Bool)) (k : ℕ) : List (ℕ × Bool) :=
  (((slRegroupNodes ws cs).1.reverse).take k).map fun q => (q, true)

/-- **The closings of the removed crossings** in a reading `its` whose content is the node of the form: each
removed crossing closes its two sides, which stand next to each other, the nearer stubs first; the reading loses the
items of the crossing. -/
def slStubCloses : List (ℕ × ℕ × Bool) → List RItem → Record × BVForm → Record × BVForm × List RItem
  | [], its, rf => (rf.1, rf.2, its)
  | (key, p, inv) :: rest, its, rf =>
    let i := slLetters rf.1.program ((its.takeWhile fun it => decide (it.key ≠ key)).map fun it =>
      ({ rf.1 with program := rf.1.program } : Record).slItemFlag it)
    let q := slNearNode rf.1.program p inv
    let rf' := closeStep i q.1 ({ rf.1 with program := q.2 }, rf.2)
    slStubCloses rest (its.filter fun it => decide (it.key ≠ key)) rf'

/-- **The items of the restored box regrouped along an optional output list** `C` (nodes with passages): the box then
has one item for each entry of `C`, read forwards, and one for each entry of the block `V`, read backwards against its
node; nothing is done for no list. -/
def slRegroupOut (V : List (ℕ × Bool)) : Option (List (ℕ × Bool)) → Record × BVForm → Record × BVForm
  | none, rf => rf
  | some C, rf => slRegroup ((C.map fun x => (x.1, !x.2)) ++ V.reverse) rf

/-! ## The retirement of a closed tree into the content of a face -/

section Retire

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The retirement of a closed tree** into a content `V X` with its form (Lemma 14.22, proof of Lemma 14.23): the
box of the tree `t` in normal form on the wire `N` (the number `n` when the normal form has no legs, `slUnitBox`) (`nX` the letters of `X`), with the cups of the crossings removed from the tree `t₀` before
its normal form (`stubs`, the steps of the normal form), the box regrouped along the entries of the contour of `t₀`
with those crossings removed before the cups are placed, and, for an output list `C'` (`cf`), regrouped after the
cups to `C' V^∨` (`slRegroupOut`); juxtaposed after the content, the result rotated by the block `V` and `V` closed
against `V^∨`, both item by item through one node for each item of `V` whose string is the dual of the string of the
item (`slRegroupNodes`). The content becomes `X C^∨` for the contour `V C` of `t₀`, read as `X C'` for an output list. -/
def slRetire (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (s : Bool) (t t₀ : RTree) (N : ℕ)
    (stubs : List (ℕ × ℕ × Bool)) (V : List (ℕ × Bool)) (nX : ℕ) (cf : Option (List (ℕ × Bool)))
    (rf : Record × BVForm) : Record × BVForm :=
  let ws := rf.1.program
  let rb := slBoxOf ops scale s t N rf.1
  let rbg := slRegroup t₀.clearStubs.contour.reverse rb
  let rbc := slCupChain ws (slStubCups ws t₀ stubs) rbg
  let rbo := slRegroupOut V cf rbc
  let nV := slRegroupNodes rbo.1.program V
  let V' := nV.1.map fun q => (q, true)
  let rj := slJuxtStep ops rbo.2 ({ rbo.1 with program := nV.2 }, rf.2)
  let rr := slRotItems ops V' rj
  slCloseItems (nX + (slLetters ws t₀.contour - slLetters ws V)) V' rr

end Retire


/-! ## The move -/

/-- **The items of the graft at `Q_y` read before the block ends**: along the hanging trees `fs` of the stretch on
the edge of the leaf's dart, a tree of the right side gives its contour, a tree of the left side the near side of its
crossing. -/
def ygNearCount : List (Bool × RTree) → List (Option ℕ) → ℕ
  | [], _ => 0
  | f :: fs, nodes =>
    if f.1 then f.2.contour.length + ygNearCount fs nodes
    else (match nodes.headD none with
      | some _ => 1
      | none => 0) + ygNearCount fs nodes.tail

/-- The stored form of a node (the node itself without wires when none is stored). -/
def Record.slFormOf (r : Record) (n : ℕ) : BVForm := (r.forms.find? fun f => decide (f.node = n)).getD ⟨n, none, none, n⟩

section Move

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The shaded doubled leaf on a record at the dart `d`, read at `d`** (Lemma 14.9(b) with Lemma 14.22): `none`
when the box test of a closed tree returns `none` (its value is `0`), and otherwise the record after the move. -/
def shadedLeafOpAt (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) (r : Record) (d : ℕ) : Option Record :=
  let c := r.graph
  let s := c.slSide d
  let pt := r.slParts d
  let b := r.sbKeyBound
  let keep := ubKeep c d
  let tu := r.slLeafTree d
  let th := r.slHubTree d
  let vu := if s then pt.vy else pt.vx
  let vh := if s then pt.vx else pt.vy
  let gu := if s then pt.yg else pt.xg
  let gh := if s then pt.xg else pt.yg
  let tu₀ := closedWith vu.1.2 gu
  let th₀ := closedWith vh.1.2 gh
  let ws := r.slProgram d
  let steps := pt.steps
  let stubs := NormStep.stubs steps
  let iW := faceOf r (c.L d)
  let f := r.faces.getD iW ([], [], 0)
  let g := endAt r.program f (c.L d)
  let en := g.2.1
  let A := stretchItemsOf ((r.stretches.lookup (c.R (c.L d))).getD [])
  let Bs := stretchItemsOf ((r.stretches.lookup d).getD [])
  let segR := (en.getD (en.length - 2) []).drop Bs.length
  let rest := ((en.take (en.length - 2)).reverse).flatten
  let fl := r.slItemFlag
  let nX := slLetters r.program ((segR ++ rest ++ A).map fl)
  let Y₀ := (f.2.1.drop (f.1.idxOf (c.L d) + 1)).reverse.flatten
  let rf₀ : Record × BVForm := ({ r with program := ws }, r.slFormOf f.2.2)
  let rf₂ := slRotItems ops (A.map fl) (slRotItems ops (Y₀.map fl) rf₀)
  let cntU := vu.1.2.contour.length +
    (if s then ygNearCount pt.J pt.sL.1 else if pt.sI.1.isSome then 1 else 0)
  let V := tu₀.contour.take cntU
  let Lc := stretchContour ((pt.J ++ pt.I).filter fun f => !f.1)
  let Cfine := if s then Lc ++ dualList (stretchContour pt.I) else stretchContour pt.I ++ dualList Lc
  let forms₀ := r.forms.filter fun h => decide (h.node ≠ f.2.2)
  match test (s, tu, ws) with
  | none => none
  | some N =>
    let rf₃ := slRetire ops scale s tu tu₀ N stubs V nX (some Cfine) rf₂
    if c.slFinal d then
      match test (!s, th, ws) with
      | none => none
      | some N' =>
        let V₂ := th₀.contour
        let rf₄ := slRetire ops scale (!s) th th₀ N' stubs V₂ 0 none rf₃
        some { graph := ubCode c d
               vertexTrees := []
               stretches := []
               faces := [([], [], rf₄.2.node)]
               program := rf₄.1.program
               exprs := rf₄.1.exprs
               forms := forms₀ ++ [rf₄.2]
               q := r.q - 1 }
    else
      let rf₄ := slRotItems ops (segR.map fl) rf₃
      let rr : RItem → RItem := fun it => (it.reroot b pt.vy.2).reroot b pt.vx.2
      let e₁' := en.headD [] ++ gh.ritems ++ segR
      let ments := (e₁' :: (en.drop 1).dropLast.dropLast).map fun e => NormStep.applyAll steps (e.map rr)
      let darts := g.1.dropLast.dropLast
      let stubsH := stubs.filter fun x => decide (x.1 ∉ tu₀.keys)
      let ments₀ := (e₁' :: (en.drop 1).dropLast.dropLast).map fun e => e.map rr
      let cl := slStubCloses stubsH (Record.faceReading (darts, ments₀, 0)) rf₄
      let ments' := ments.map fun e => e.filter fun it => decide (it.key ∉ stubsH.map Prod.fst)
      let merged := renumberFace keep (darts, ments', cl.2.1.node)
      let fi : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ :=
        fun f => renumberFace keep (f.1, f.2.1.map fun e => NormStep.applyAll steps (e.map rr), f.2.2)
      let iu := if s then pt.iy else pt.ix
      let ih := if s then pt.ix else pt.iy
      some { graph := ubCode c d
             vertexTrees := ((r.vertexTrees.set ih (vh.1.1, th)).eraseIdx iu).map
               fun v => (rankBelow keep v.1, v.2)
             stretches := (r.stretches.filter fun s => keep s.1).map fun s => (rankBelow keep s.1, s.2)
             faces := r.faces.mapIdx fun i f => if i = iW then merged else fi f
             program := cl.1.program
             exprs := cl.1.exprs
             forms := forms₀ ++ [cl.2.1]
             q := r.q - 1 }

/-- **The dart at which the shaded doubled leaf is read**: in the final digon with the leaf on the shore `L`, the
other dart of the bigon, whose leaf is on the shore `R`; otherwise `d`. -/
def DartCode.slDart (c : DartCode) (d : ℕ) : ℕ := if c.slFinal d && !c.slSide d then c.F d else d

/-- **The shaded doubled leaf on a record at the dart `d`** (Lemma 14.9(b) with Lemma 14.22): the move read at
`slDart d`; `none` when the box test of a closed tree returns `none` (its value is `0`), and otherwise the record
after the move. -/
def shadedLeafOp (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) (r : Record) (d : ℕ) : Option Record :=
  shadedLeafOpAt ops test scale r (r.graph.slDart d)

end Move

end SymPlGH.Paper.Section14Record
