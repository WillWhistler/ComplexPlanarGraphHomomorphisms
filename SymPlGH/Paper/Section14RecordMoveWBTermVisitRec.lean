module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitDefs
public import SymPlGH.Paper.Section14RecordItemKs

/-!
# The unshaded bigon on records: the visit as a record operation (Theorem 14.10, `The diagram`)

The contents of the faces after the visit (proof of Theorem 14.10, `The diagram`: "the consecutive crossings are
joined through the unshaded faces along that part, whose contents are juxtaposed with cups of `T`"). For each face,
with the old reading `O`, the new reading `N` and the cups `C` of the face:

* the new reading without the items of the cups is the old reading rotated, once the two sides of `κQ` are read as
  the entering side of the first visit and the leaving side of the last (`WBVisitKeys.unrename`); the content is
  rotated by the first `k₁` items of `O` (`Record.rotItems`);
* the reading `N` is read from its last item when a cup joins its last item to its first (`wrap`); the cups are
  placed from left to right at their letter positions in that reading (`Record.cupFace`);
* when a cup wraps, the content is rotated back by the first item (the leaving side of that cup).

Every placing of a cup and every rotation writes the nodes of the map of the stored form with it
(`formSound_placeCup`, `formSound_rotateNodes`); the stored form of the content is replaced by the new one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Operations on one face -/

/-- The number of letters of a list of items. -/
def itemsLen (ws : WordProgram) (its : List RItem) : ℕ := (its.map fun it => (ws.word it.node).length).sum

namespace Record

variable (r : Record)

/-- A node appended to the program. -/
def pushWord (n : WordNode ℕ ℕ) : Record := { r with program := r.program ++ [n] }

/-- The content of the face `fi` replaced by the node `c`. -/
def setContent (fi c : ℕ) : Record :=
  { r with faces := r.faces.modify fi fun f => (f.1, f.2.1, c) }

/-- The stored form of the node `c` replaced by `g`. -/
def setForm (c : ℕ) (g : BVForm) : Record :=
  { r with forms := r.forms.map fun h => if h.node = c then g else h }

/-- The content of the face `fi`. -/
def contentOf (fi : ℕ) : ℕ := (r.faces.getD fi ([], [], 0)).2.2

/-- **A cup placed in the content of the face `fi`** at the letter `pos`, with its stored form: the cup of the string
of `P` placed in the map and in the node. -/
def cupFace (P fi pos : ℕ) : Record :=
  match r.formOfNode (r.contentOf fi) with
  | none => r
  | some fm =>
    (((r.pushExprs [.placeCup P fm.map pos, .placeCup P fm.node pos]).setContent fi (r.exprs.length + 1)).setForm
      fm.node ⟨r.exprs.length + 1, fm.right, fm.left, r.exprs.length⟩)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The content of the face `fi` rotated by its first `k` letters**, across the string of the node `p`, with its
stored form. -/
def rotFace (ops : KitFormOps K Kt letters bank Gen) (fi p k : ℕ) : Record :=
  match r.formOfNode (r.contentOf fi) with
  | none => r
  | some fm =>
    (((r.pushExprs (rotateNodes ops r fm p k)).setContent fi (r.exprs.length + 4)).setForm fm.node
      (rotateForm ops r fm p))

/-- **The content of the face `fi` rotated by its first item `it`**: across the dual of the string of that item, a
node of the program written for it when needed. -/
def rotItemFace (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) : Item → Record
  | .node p true => r.rotFace ops fi p (r.program.word p).length
  | .node p false => (r.pushWord (.dual p)).rotFace ops fi r.program.length (r.program.word p).length
  | .wire a => (r.pushWord (.letter a.1 (!a.2))).rotFace ops fi r.program.length 1

end Record

/-- **The content of the face `fi` rotated by the items `its`**, one after the other. -/
def Record.rotItems {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) : List Item → Record → Record
  | [], r => r
  | it :: its, r => Record.rotItems ops fi its (r.rotItemFace ops fi it)

/-- The cups placed at the letter positions `ps`, from left to right. -/
def Record.cupsAt (P fi : ℕ) : List ℕ → Record → Record
  | [], r => r
  | pos :: ps, r => Record.cupsAt P fi ps (r.cupFace P fi pos)

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- The entering side of the first visit and the leaving side of the last read as the two sides of `κQ`. -/
def unrename (it : RItem) : RItem :=
  if (V.visitList r).head?.map (fun z => (V.enterOf r z).ks) = some it.ks then ⟨V.kQ, some false, V.PQ⟩
  else if (V.visitList r).getLast?.map (fun z => (V.leaveOf r z).ks) = some it.ks then ⟨V.kQ, some true, V.PQ⟩
  else it

/-- The item is a side of a cup of the list. -/
def inCups (C : List (RItem × RItem)) (it : RItem) : Bool := C.any fun c => c.1.ks == it.ks || c.2.ks == it.ks

/-- A cup of the list joins the last item of the reading to its first. -/
def wraps (C : List (RItem × RItem)) (N : List RItem) : Bool :=
  C.any fun c => (N.getLast?.map RItem.ks == some c.1.ks) && (N.head?.map RItem.ks == some c.2.ks)

/-- The new reading of a face, read from its last item when a cup wraps. -/
def startReading (C : List (RItem × RItem)) (N : List RItem) : List RItem :=
  if wraps C N then N.rotate (N.length - 1) else N

/-- The number of items of the old reading `O` before the first item of the new reading without the cups. -/
def shift (C : List (RItem × RItem)) (O N : List RItem) : ℕ :=
  match ((startReading C N).filter fun it => !inCups C it).head? with
  | none => 0
  | some a => O.findIdx fun it => it.ks == (V.unrename r a).ks

/-- The letter positions of the cups in the reading `N'`, from left to right. -/
def cupPositions (C : List (RItem × RItem)) (N' : List RItem) : List ℕ :=
  ((List.range N'.length).filter fun j => C.any fun c => some c.1.ks == (N'[j]?).map RItem.ks).map
    fun j => itemsLen r.program (N'.take j)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The content of one face after the visit**: rotated to the new reading, the cups placed, rotated back when a
cup wraps. The readings and cups are those of the record `r` before the visit; the operations act on `s`. -/
def contentStep (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) (s : Record) : Record :=
  let f := r.faces.getD fi ([], [], 0)
  let C := V.faceCups r f
  let O := Record.faceReading f
  let N := Record.faceReading (V.faceAfter r f)
  let s₁ := Record.rotItems (K := K) ops fi ((O.take (V.shift r C O N)).map r.itemOf) s
  let s₂ := Record.cupsAt V.PQ fi (cupPositions r C (startReading C N)) s₁
  if wraps C N then s₂.rotItemFace (K := K) ops fi (.node V.PQ false) else s₂

/-- **The record after the visit** (proof of Theorem 14.10, `The diagram`): the vertex trees, the stretches and the
readings of the faces after the visit, and the contents of the faces, face by face. -/
def visitRecord (ops : KitFormOps K Kt letters bank Gen) : Record :=
  (List.range r.faces.length).foldl (fun s fi => V.contentStep (K := K) r ops fi s)
    { r with
      vertexTrees := r.vertexTrees.map (V.vertexTree r)
      stretches := r.stretches.map (V.stretchAfter r)
      faces := r.faces.map (V.faceAfter r) }

end WBVisitKeys

end SymPlGH.Paper.Section14Record
