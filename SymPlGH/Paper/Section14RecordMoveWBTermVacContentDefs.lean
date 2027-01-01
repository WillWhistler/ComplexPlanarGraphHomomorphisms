module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacFacesEntries
public import SymPlGH.Paper.Section14RecordMoveWBTermForm
public import SymPlGH.Paper.Section14RecordFormsRotate
public import SymPlGH.Paper.Section14RecordKitFormOpsHold

/-!
# The unshaded bigon on records: the contents after the vacuum step (Theorem 14.10, `The content`)

The base vector `β_N` of the left side of the stored form `J(β_{N'} ⊗ β_N)` of the disk leaves the disk through the
crossing on the leg of the deleted `Q` (proof of Theorem 14.10, `The content`). On the contents:

* **the disk** reads the emitted vector `G(β_{N'})` of the term (B5), `G = (J ⊗ 1_{M^∨})(1_{N'} ⊗ cup of M)` with
  `M` the letter of `N` (`vacDiskNodes`); its form is the node itself, read as the map `G` applied to the base vector
  `β_{N'}` (a box of the kit at `baseTag`, or the box `1` on the empty string without a right wire);
* **the face beyond the stem** of the deleted `Q` (holding the dart `kb`) reads its old content with `β_N` placed at
  the far side of the crossing: the content is rotated to start there, juxtaposed with `β_N` (with its form, the
  identity on `M`, and the gathering map of the kit), and rotated back (`vacBeyondStep`). Each rotation runs across a
  node of the program whose string is the dual of the rotated letters, written item by item (`dualChain`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Small record operations -/

namespace Record

variable (r : Record)

/-- Nodes appended to the program. -/
def vacPushWords (ns : List (WordNode ℕ ℕ)) : Record := { r with program := r.program ++ ns }

/-- The content of the face `fi` replaced by the node `c`. -/
def vacSetContent (fi c : ℕ) : Record := { r with faces := r.faces.modify fi fun f => (f.1, f.2.1, c) }

/-- The stored form of the node `c` replaced by `g`. -/
def vacSetForm (c : ℕ) (g : BVForm) : Record := { r with forms := r.forms.map fun h => if h.node = c then g else h }

/-- The index of the face holding the dart `j`. -/
def vacFaceIdx (j : ℕ) : ℕ := r.faces.findIdx fun f => decide (j ∈ f.1)

/-- The string of an item read as the dual of the string of its node (`Record.itemWord`). -/
def itemDualFlag (it : RItem) : Bool :=
  let inv := ((r.rtrees.map (RTree.invOf it.key)).reduceOption.headD false)
  match it.side with
  | some false => !inv
  | some true => inv
  | none => false

end Record

/-- **A node whose string is the dual of the string an item reads**, written from `base`: its own node, or the dual
of it. -/
def dualItemNode (r : Record) (base : ℕ) (it : RItem) : List (WordNode ℕ ℕ) × ℕ :=
  if r.itemDualFlag it then ([], it.node) else ([.dual it.node], base)

/-- **A node whose string is the dual of the strings a list of items reads**, written from `base`: the duals of the
items, last item first, concatenated. -/
def dualChain (r : Record) : ℕ → List RItem → List (WordNode ℕ ℕ) × ℕ
  | _, [] => ([], 0)
  | base, [it] => dualItemNode r base it
  | base, it :: it' :: rest =>
    let a := dualChain r base (it' :: rest)
    let b := dualItemNode r (base + a.1.length) it
    (a.1 ++ b.1 ++ [.cat a.2 b.2], base + a.1.length + b.1.length)

/-! ## The disk -/

section Disk

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The nodes of the emitted vector of the disk**, written after `n` expression nodes, for the map `j` of the form,
its right wire (with the node `pB` of its letter), the node `pA` of the letter `M` and the node `pAd` of its dual,
and the tag `uTag` of the box `1`: the map `G` (the gathering map of the right wire alone, a fixed map of the kit from
its base vector to itself, beside the cup), the base vector, and `G` applied to it. -/
def vacDiskNodes (ops : KitFormOps K Kt letters bank Gen) (uTag n j pA pAd pB : ℕ) : Option ℕ → List ENode
  | some b => [.fixedMap (ops.holdTag true b) [pB] [pB], .cup pA, .mtensor n (n + 1), .ident pAd,
      .mtensor j (n + 3), .mcomp (n + 2) (n + 4), .fixed (ops.baseTag b) [] [pB], .apply (n + 5) (n + 6)]
  | none => [.cup pA, .ident pAd, .mtensor j (n + 1), .mcomp n (n + 2), .fixed uTag [] [], .apply (n + 3) (n + 4)]

/-- The address of the map `G` among the nodes of the emitted vector. -/
def vacDiskMap (n : ℕ) : Option ℕ → ℕ
  | some _ => n + 5
  | none => n + 3

/-- The address of the emitted vector. -/
def vacDiskNode (n : ℕ) : Option ℕ → ℕ
  | some _ => n + 7
  | none => n + 5

/-- **The disk after the vacuum step**: the program gets the dual of the letter `M` (at `pA`) and the letter of the
right wire; the emitted vector is written and stored with its form, and is the content of the face `fi`. -/
def vacDiskStep (ops : KitFormOps K Kt letters bank Gen) (uTag pA fi : ℕ) (fm : BVForm) (r : Record) : Record :=
  let r₁ := r.vacPushWords ([.dual pA] ++ fm.right.toList.map fun b => .letter (K.wire b).1 (K.wire b).2)
  let n := r.exprs.length
  ((r₁.pushExprs (vacDiskNodes ops uTag n fm.map pA r.program.length (r.program.length + 1) fm.right)).vacSetContent fi
    (vacDiskNode n fm.right)).vacSetForm fm.node ⟨vacDiskNode n fm.right, fm.right, none, vacDiskMap n fm.right⟩

end Disk

/-! ## The face beyond the stem -/

section Beyond

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The letters of the items of a list, with the strings of `r`. -/
def itemsLetters' (r : Record) (its : List RItem) : ℕ := (its.flatMap r.itemWord).length

/-- **A rotation of a content with its form by the letters of the items `Y`** (none when `Y` is empty): the dual chain
of `Y` is written into the program, then the nodes of the rotation (`rotateNodes`). The items' strings are those of
the record `r₀`. -/
def vacRotStep (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (Y : List RItem) (rf : Record × BVForm) :
    Record × BVForm :=
  if Y = [] then rf
  else
    let ch := dualChain r₀ rf.1.program.length Y
    let r₁ := rf.1.vacPushWords ch.1
    (r₁.pushExprs (rotateNodes ops r₁ rf.2 ch.2 (itemsLetters' r₀ Y)), rotateForm ops r₁ rf.2 ch.2)

/-- The letter nodes of the wires of a list of optional wires. -/
def wireNodes (K : RecordKit) (os : List (Option ℕ)) : List (WordNode ℕ ℕ) :=
  (os.flatMap Option.toList).map fun b => .letter (K.wire b).1 (K.wire b).2

/-- The addresses of the letter nodes of a list of optional wires, from `base`. -/
def wireAddrs (base : ℕ) : List (Option ℕ) → List ℕ
  | [] => []
  | none :: os => wireAddrs base os
  | some _ :: os => base :: wireAddrs (base + 1) os

/-- **The juxtaposition of a content with its form and the base vector `β_N`** on the node `pA` of its letter: the
base vector with its form (its map the gathering map of `N` alone, a fixed map of the kit from its base vector to
itself), the letters of the wires of the gathering map, the gathering map of
the kit, and the nodes of the juxtaposition (`juxtNodes`). -/
def vacJuxtStep (ops : KitFormOps K Kt letters bank Gen) (N pA : ℕ) (rf : Record × BVForm) : Record × BVForm :=
  let r := rf.1
  let f₁ := rf.2
  let n := r.exprs.length
  let fβ : BVForm := ⟨n, none, some N, n + 1⟩
  let gR := ops.gatherR f₁.right f₁.left none (some N)
  let gL := ops.gatherL f₁.right f₁.left none (some N)
  let r₁ := (r.pushExprs [.fixed (ops.baseTag N) [] [pA], .fixedMap (ops.holdTag false N) [pA] [pA]]).vacPushWords
    (wireNodes K [gR, gL, f₁.right, f₁.left])
  let b := r.program.length
  let src := wireAddrs b [gR, gL]
  let tgt := wireAddrs (b + src.length) [f₁.right, f₁.left] ++ [pA]
  let r₂ := r₁.pushExpr (.fixedMap (ops.gatherTag f₁.right f₁.left none (some N)) src tgt)
  (r₂.pushExprs (juxtNodes r₂.exprs.length f₁ fβ (n + 2) (ops.gatherConst f₁.right f₁.left none (some N))),
    ⟨r₂.exprs.length + 3, gR, gL, r₂.exprs.length + 2⟩)

/-- **The face beyond the stem after the vacuum step**: the content of the face `fj` (with the form `fm`) rotated by
the letters of the items `Y₁` before the place of `β_N`, juxtaposed with `β_N`, and rotated back by the letters of
the items `Y₂` after it; the result is the content of `fj`, with its form. -/
def vacBeyondStep (ops : KitFormOps K Kt letters bank Gen) (r₀ : Record) (N pA fj : ℕ) (fm : BVForm)
    (Y₁ Y₂ : List RItem) (r : Record) : Record :=
  let rf := vacRotStep ops r₀ Y₂ (vacJuxtStep ops N pA (vacRotStep ops r₀ Y₁ (r, fm)))
  (rf.1.vacSetContent fj rf.2.node).vacSetForm fm.node rf.2

end Beyond

end SymPlGH.Paper.Section14Record
