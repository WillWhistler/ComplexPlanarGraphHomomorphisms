module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRecord
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBox

/-!
# The runs of the shaded doubled leaf: the records between the box (Lemma 14.39(d))

The step from the record before the box (`Record.slPreBox`) to the record after it (`Record.slBoxRec`) goes through
four records.

* `Record.slTreeRec`: the same items, with the closed tree `tu₀` of the leaf as one tree, in the place of the re-rooted
  tree of the leaf. The crossing `2b` and the trees of the left side (leaf at `x`), or the crossings of the trees of the
  left side and the trees of the right side (leaf at `y`), are no trees of their own any more.
* `Record.slTreeBoxed`: `tu₀` put into a box (`Record.treeBoxed`): a fresh crossing for every item of `tu₀`, by its
  node; every face reads the near side of the fresh crossing where it read the item; a new last face reads the far
  sides, the items backwards. It holds the box of the leaf with its cups, regrouped along the contour of `tu₀`
  (`Record.slCoarse`), before it is regrouped along its output list.
* `Record.slUncupped`: the cups of `W` absorbed. Only the fresh crossings of the entries of `V` stay. `W` reads their
  near sides, then `S_h M'`, and holds the rotated content of `W`; the box face reads the items that the cups paired
  with the graft part, then the far sides of the fresh crossings backwards.
* `Record.slRenoded`: the box regrouped along its output list (`Record.slBoxR`), and the fresh crossings by the nodes
  with the dual strings of the entries of `V`, with the inverse passage, read from the other side. This is the record
  after the box with the expressions of the cups still written (`Record.slRenoded_exprs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **A crossing by the node `p` with the key `key` and the inverse passage**, as a tree of its own, when there is a
node. -/
def crossTreeOf (key : ℕ) : Option ℕ → List (ℕ × RTree)
  | some p => [(0, RTree.crossing key p true (.equality .nil))]
  | none => []

/-! ## A tree put into a box, as a record -/

/-- **The near side of the fresh crossing of an item of `t`**, in place of the item; other items stay. -/
def boxNear (t : RTree) (kf : ℕ → ℕ) (it : RItem) : RItem :=
  if it.key ∈ t.keys then ⟨kf (tIdx t it.key it.sideCode), some false, it.node⟩ else it

/-- **The fresh crossings of the items of `t`**, each a tree of its own, by the node of its item, with the passage
under which its near side reads what the item read. -/
def Record.freshTrees (r : Record) (t : RTree) (kf : ℕ → ℕ) (n : ℕ) : List (ℕ × RTree) :=
  (List.range n).map fun j =>
    (0, .crossing (kf j) (tItem t j).node (!Record.sideDual r (tItem t j).key (tItem t j).sideCode) (.equality .nil))

/-- **The tree `t` at the vertex `i` put into a box** with the content `c`: the tree emptied, the fresh crossings
appended, every face reading the near sides in place of the items of `t`, and a new last face reading the far sides,
the items backwards. -/
def Record.treeBoxed (r : Record) (i : ℕ) (t : RTree) (kf : ℕ → ℕ) (c : ℕ) : Record :=
  { r with
    vertexTrees := r.vertexTrees.set i ((r.vertexTrees.getD i (0, .equality .nil)).1, .equality .nil) ++
      r.freshTrees t kf t.ritems.length
    faces := r.faces.map (fun f => (f.1, f.2.1.map (List.map (boxNear t kf)), f.2.2)) ++
      [([], [(List.range t.ritems.length).reverse.map fun j => ⟨kf j, some true, (tItem t j).node⟩], c)] }

namespace Record

/-! ## The four records -/

section Steps

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-- The place of the re-rooted tree of the leaf among the vertex trees. -/
def slTuIdx : ℕ := if r.graph.slSide d then (r.sbParts d).iy else (r.sbParts d).ix

/-- The root of the re-rooted tree of the leaf. -/
def slTuRoot : ℕ := (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.1

/-- **The new crossings that are no part of the closed tree of the leaf**: those of the trees of the left side for the
leaf at `x`, the crossing `2b` for the leaf at `y`. -/
def slMidTrees : List (ℕ × RTree) :=
  if r.graph.slSide d then crossTreeOf (2 * r.sbKeyBound) (r.sbParts d).sI.1
  else sbStretchCross (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1

theorem sbNewCross_eq : r.sbNewCross d = crossTreeOf (2 * r.sbKeyBound) (r.sbParts d).sI.1 ++
    sbStretchCross (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 := by
  unfold sbNewCross crossTreeOf; cases (r.sbParts d).sI.1 <;> rfl

theorem slBoxTrees_eq : r.slBoxTrees ops scale R d N =
    (r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, .equality .nil) ++ r.slMidTrees d ++
      (r.slBoxPs ops scale R d N).map fun x => (0, RTree.crossing x.1 x.2 true (.equality .nil)) := by
  unfold slBoxTrees slTuIdx slTuRoot slMidTrees crossTreeOf
  cases r.graph.slSide d <;> cases (r.sbParts d).sI.1 <;> rfl

/-- **The record before the box with the closed tree of the leaf as one tree.** -/
def slTreeRec : Record :=
  { r.slPreBox ops R d with
    vertexTrees := (r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, r.slTu₀ d) ++ r.slMidTrees d
    stretches := r.slBoxStretches d }

/-- The fresh keys of the items of the closed tree of the leaf. -/
def slBoxKf : ℕ → ℕ := fun j => r.slFreshKey ops R d + j

/-- **The box of the leaf with its cups, regrouped along the contour of the closed tree**, before it is regrouped along
its output list. -/
def slCoarse : Record × BVForm :=
  slCupChain (r.slRf₂ ops d).1.program (slStubCups (r.slRf₂ ops d).1.program (r.slTu₀ d) (r.slStubs d))
    (slRegroup (r.slTu₀ d).clearStubs.contour.reverse
      (slBoxOf ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1))

theorem slBoxR_eq : r.slBoxR ops scale d N = slRegroupOut (r.slV d) (some (r.slCfine d)) (r.slCoarse ops scale d N) :=
  rfl

/-- **The closed tree of the leaf put into the box** with its cups regrouped along its contour. -/
def slTreeBoxed : Record :=
  (r.slTreeRec ops R d).treeBoxed (r.slTuIdx d) (r.slTu₀ d) (r.slBoxKf ops R d) (r.slCoarse ops scale d N).2.node

/-- The number of entries of `V`. -/
abbrev slNV₀ : ℕ := (r.slV d).length

/-- The near sides of the fresh crossings of the entries of `V`. -/
def slVNear : List RItem :=
  (List.range (r.slNV₀ d)).map fun j => ⟨r.slBoxKf ops R d j, some false, (tItem (r.slTu₀ d) j).node⟩

/-- The far sides of the fresh crossings of the entries of `V`, the last first. -/
def slVFar : List RItem :=
  (List.range (r.slNV₀ d)).reverse.map fun j => ⟨r.slBoxKf ops R d j, some true, (tItem (r.slTu₀ d) j).node⟩

/-- **The cups of `W` absorbed** (see the head of the file). -/
def slUncupped : Record :=
  { r.slTreeBoxed ops scale R d N with
    vertexTrees := (r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, .equality .nil) ++ r.slMidTrees d ++
      (r.slTreeRec ops R d).freshTrees (r.slTu₀ d) (r.slBoxKf ops R d) (r.slNV₀ d)
    faces := ((r.slPreBox ops R d).faces.set (Section14Record.faceOf r (r.graph.L d))
        ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
          [r.slVNear ops R d ++ (r.slBoxSg d ++ r.slBoxM d)], (r.slRf₂ ops d).2.node)) ++
      [([], [r.slBoxCr d ++ r.slVFar ops R d], (r.slCoarse ops scale d N).2.node)] }

/-- **The box regrouped along its output list**, the fresh crossings of the entries of `V` still by the nodes of their
items. -/
def slRegrouped : Record :=
  { r.slUncupped ops scale R d N with
    faces := ((r.slPreBox ops R d).faces.set (Section14Record.faceOf r (r.graph.L d))
        ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
          [r.slVNear ops R d ++ (r.slBoxSg d ++ r.slBoxM d)], (r.slRf₂ ops d).2.node)) ++
      [([], [r.slBoxCr d ++ r.slVFar ops R d], (r.slBoxR ops scale d N).2.node)] }

/-- **The box regrouped along its output list and the fresh crossings re-noded** (see the head of the file). -/
def slRenoded : Record := { r.slBoxRec ops scale R d N with exprs := (r.slPreBox ops R d).exprs }

theorem slRenoded_exprs : (r.slRenoded ops scale R d N).exprs = (r.slCupExprs ops R d).1 := rfl

theorem slBoxRec_eq_renoded : r.slBoxRec ops scale R d N = { r.slRenoded ops scale R d N with exprs := R.exprs } := rfl

end Steps

end Record

end SymPlGH.Paper.Section14Record
