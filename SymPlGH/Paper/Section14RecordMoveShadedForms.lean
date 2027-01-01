module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesParts
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRot
public import SymPlGH.Paper.Section14RecordKitFormClose
public import SymPlGH.Paper.Section14RecordMoveShadedStringPieces

/-!
# The shaded bigon on records with the stored forms (Lemma 14.9(a), proof of Lemma 14.23, `Boxes`)

The record operation of the shaded bigon writes the merged content of the two faces across the bigon with its
base-vector form (proof of Lemma 14.23, `The stored forms`). Every operation is made on the content of a face of the
record with its stored form:

* the content of the first face is rotated item by item past the items of the face after the corner `Q_y` and the
  items of the stretch `I` at the head of the entry of `Q_y` (`Record.rotItems`); the content of the second face past
  the items after `P_x` and those of `J`;
* the cup of the string `pL` of the trees of the left side is placed at the head of the first content, piece by piece
  of the string (the cups nested), which is then rotated past `pL`; the cup of the string `pI` of `I` at the head of
  the second content, piece by piece, rotated past `pI` (`Record.sbWrapF`); the pieces of a string are the nodes
  that read the strings of the items of its contour inside it: the node of an item, or the dual written for it in
  the string (`Record.sbLeftPieces`, `Record.sbIPieces`);
* the second content is juxtaposed with the first, with the gathering map of the kit on their base vectors
  (`Record.sbJuxt`);
* the result is rotated past `pI^∨` and the rest of the entry of `P_x`;
* each crossing that the normal forms remove on a leg that ends nowhere is closed, against the dual of its node when
  its near side reads the node (`Record.sbCloses`).

The operations run on the record with the program of the move, its two faces across the bigon first
(`Record.sbScratch`); after the juxtaposition the first face is taken out. `Record.sbF` is the record after the move:
the record `Record.sb` with this program, these expressions and these forms, and the merged face holding the new
content.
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

/-- The letter nodes of the program for a list of bank wires. -/
def sbWireNodes (K : RecordKit) (ws : List ℕ) : List (WordNode ℕ ℕ) :=
  ws.map fun b => .letter (K.wire b).1 (K.wire b).2

/-- The wires of two optional sides, the right one first. -/
def sbOptWires (R L : Option ℕ) : List ℕ := R.toList ++ L.toList

/-- **The juxtaposition of the content of the face `fB` with that of the face `fD`**, with their stored forms: the
letters of the bank wires of the new form and of the two old ones are written to the program, then the gathering map
of the kit on them, then `juxtNodes`; the content of `fB` becomes the juxtaposition, with the new form. -/
def sbJuxt (ops : KitFormOps K Kt letters bank Gen) (fB fD : ℕ) : Record :=
  match r.formOfNode (r.contentOf fB), r.formOfNode (r.contentOf fD) with
  | some f₁, some f₂ =>
    let R := ops.gatherR f₁.right f₁.left f₂.right f₂.left
    let L := ops.gatherL f₁.right f₁.left f₂.right f₂.left
    let src := sbOptWires R L
    let tgt := sbOptWires f₁.right f₁.left ++ sbOptWires f₂.right f₂.left
    let n₀ := r.program.length
    let g := r.exprs.length
    let r₁ : Record := { r with program := r.program ++ sbWireNodes K (src ++ tgt) }
    let r₂ := r₁.pushExprs ([.fixedMap (ops.gatherTag f₁.right f₁.left f₂.right f₂.left)
      ((List.range src.length).map (n₀ + ·)) ((List.range tgt.length).map (n₀ + src.length + ·))] ++
      juxtNodes (g + 1) f₁ f₂ g (ops.gatherConst f₁.right f₁.left f₂.right f₂.left))
    { r₂ with
      faces := r₂.faces.modify fB fun f => (f.1, f.2.1, g + 4)
      forms := (r₂.forms.filter fun h => h.node ≠ f₂.node).map fun h =>
        if h.node = f₁.node then ⟨g + 4, R, L, g + 3⟩ else h }
  | _, _ => r

/-- **The closing of the content of the face `fi` at the letter `pos`** against the string of the node `p`, or of
its dual (written to the program) when `dual` holds, with its stored form. -/
def sbClose (fi pos p : ℕ) (dual : Bool) : Record :=
  let r₀ : Record := if dual then { r with program := r.program ++ [.dual p] } else r
  let p₀ := if dual then r.program.length else p
  match r₀.formOfNode (r₀.contentOf fi) with
  | some fm =>
    ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi (r₀.exprs.length + 1)).setForm
      fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩
  | none => r₀

end Record

/-- **The closings of the removed crossings** in the content of the face `fi` whose reading is `its` (the lengths
read on the program `ws`): each removed crossing (key, node, orientation) closes its two sides, which stand next to
each other, its near side first; the closing is against the node when the near side reads the node (the inverse
passage) and against its dual otherwise. -/
def Record.sbCloses (ws : WordProgram) (fi : ℕ) : List (ℕ × ℕ × Bool) → List RItem → Record → Record
  | [], _, r => r
  | (key, p, inv) :: rest, its, r =>
    Record.sbCloses ws fi rest (its.filter fun it => decide (it.key ≠ key))
      (r.sbClose fi (sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key))) p (!inv))

namespace Record

variable (r : Record) (d : ℕ)

/-- The face across the edge of `e₁` (the face of `Q_y`). -/
abbrev sbI₁ : ℕ := SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbQ d)

/-- The face across the edge of `e₂` (the face of `P_x`). -/
abbrev sbI₂ : ℕ := SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbP d)

/-- **The items past which the first content is rotated**: those of the entries after `Q_y`, against the walk, then
the items of the stretch `I` at the head of the entry of `Q_y`. -/
def sbRot₁ : List RItem :=
  ((r.sbF₁ d).2.1.drop ((r.sbF₁ d).1.idxOf (r.graph.sbQ d) + 1)).reverse.flatten ++
    ((r.sbF₁ d).2.1.getD ((r.sbF₁ d).1.idxOf (r.graph.sbQ d)) []).take (stretchItemsOf (r.sbParts d).I).length

/-- **The items past which the second content is rotated**: those of the entries after `P_x`, then the items of `J`. -/
def sbRot₂ : List RItem :=
  ((r.sbF₂ d).2.1.drop ((r.sbF₂ d).1.idxOf (r.graph.sbP d) + 1)).reverse.flatten ++
    ((r.sbF₂ d).2.1.getD ((r.sbF₂ d).1.idxOf (r.graph.sbP d)) []).take (stretchItemsOf (r.sbParts d).J).length

/-- **The rest of the entry of `P_x`** after the items of `J`. -/
def sbRest₂ : List RItem :=
  ((r.sbF₂ d).2.1.getD ((r.sbF₂ d).1.idxOf (r.graph.sbP d)) []).drop (stretchItemsOf (r.sbParts d).J).length

variable (ops : KitFormOps K Kt letters bank Gen)

/-- A cup placed at the head of the content of a face and rotated past its string (nothing when there is no string). -/
def sbWrap (fi : ℕ) : Option ℕ → Record → Record
  | none, r => r
  | some p, r => Record.rotItems ops fi [.node p false] (r.cupFace p fi 0)

/-- **The cups of the pieces of a string**, nested: the cup of each piece placed in the middle of the cups before
it, at the letter `pos` (the letters of the pieces before it). -/
def sbCupsP (fi : ℕ) (ws : WordProgram) : List ℕ → ℕ → Record → Record
  | [], _, s => s
  | p :: ps, pos, s => sbCupsP fi ws ps (pos + (ws.word p).length) (s.cupFace p fi pos)

/-- **The cup of a string placed at the head of the content of a face, piece by piece, and rotated past the string**
(nothing when there is no string): the cups of the pieces `pn` of the string, nested, then the rotation past the node
of the string. -/
def sbWrapF (fi : ℕ) (pn : List ℕ) : Option ℕ → Record → Record
  | none, r => r
  | some p, r => Record.rotItems ops fi [.node p false] (sbCupsP fi r.program pn 0 r)

/-- **A face taken out of the record.** -/
def dropFace (fi : ℕ) : Record := { r with faces := r.faces.eraseIdx fi }

/-- The faces of the record other than the two faces across the bigon, in order. -/
def sbRestFaces : List (List ℕ × List (List RItem) × ℕ) :=
  ((List.range r.faces.length).filter fun i => decide (i ≠ r.sbI₁ d ∧ i ≠ r.sbI₂ d)).map
    fun i => r.faces.getD i ([], [], 0)

/-- **The pieces of the string of `I`**: for each item of its contour the node, or the dual written for it. -/
def sbIPieces : List ℕ := pushAllPieces r.program (stretchContour (r.sbParts d).I)

/-- **The pieces of the strings of the trees of the left side**, tree by tree, each on the program left by the
earlier ones. -/
def sbLeftPieces : List ℕ := leftPieces (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I)

theorem sbIPieces_eq : r.sbIPieces d = pushAllPieces r.program (stretchContour (r.sbParts d).I) := rfl

theorem sbLeftPieces_eq : r.sbLeftPieces d = leftPieces (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl

theorem length_sbIPieces : (r.sbIPieces d).length = (stretchContour (r.sbParts d).I).length :=
  length_pushAllPieces _ _

theorem length_sbLeftPieces :
    (r.sbLeftPieces d).length = (stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1)).length :=
  length_leftPieces _ _

/-- **The record on which the merged content is written**: the record before the move with the program of the
move, its two faces across the bigon first (the first, then the second), then its other faces. -/
def sbScratch : Record :=
  { r with program := (r.sb d).program
           faces := r.sbF₁ d :: r.sbF₂ d :: r.sbRestFaces d }

/-- **The merged content with its form**, written on the record: the two contents rotated, wrapped in the cups,
juxtaposed (the first face then taken out, the second face holding the juxtaposition), rotated to the reading and
closed at the removed crossings. -/
def sbPipe : Record :=
  let r₀ := r.sbScratch d
  let r₁ := Record.rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) r₀
  let r₂ := Record.rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) r₁
  let r₃ := sbWrapF ops 0 (r.sbLeftPieces d) (r.sbParts d).sLL.1 r₂
  let r₄ := sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃
  let r₅ := (r₄.sbJuxt ops 1 0).dropFace 0
  let r₆ := Record.rotItems ops 0
    ((match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf) r₅
  Record.sbCloses (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
    (r.sbReading₀ d) r₆

/-- **The shaded bigon on records, with the stored forms** (Lemma 14.9(a)): the record `Record.sb` with the program,
the expressions and the forms of the merged content, the merged face holding it. -/
def sbF : Record :=
  { r.sb d with
    program := (r.sbPipe d ops).program
    exprs := (r.sbPipe d ops).exprs
    forms := (r.sbPipe d ops).forms
    faces := (r.sb d).faces.modify (if r.sbI₁ d = 0 ∨ r.sbI₂ d = 0 then 0 else (r.sb d).faces.length - 1)
      fun f => (f.1, f.2.1, (r.sbPipe d ops).contentOf 0) }

theorem sbF_graph : (r.sbF d ops).graph = (r.sb d).graph := rfl
theorem sbF_vertexTrees : (r.sbF d ops).vertexTrees = (r.sb d).vertexTrees := rfl
theorem sbF_stretches : (r.sbF d ops).stretches = (r.sb d).stretches := rfl
theorem sbF_q : (r.sbF d ops).q = (r.sb d).q := rfl
theorem sbF_trees : (r.sbF d ops).trees = (r.sb d).trees := rfl

end Record

end SymPlGH.Paper.Section14Record
