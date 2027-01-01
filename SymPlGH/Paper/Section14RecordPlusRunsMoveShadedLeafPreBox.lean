module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapSameFace
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsRot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsReroot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPreMerge

/-!
# The runs of the shaded doubled leaf: the record before the box (Lemma 14.39(d))

In the shaded doubled leaf the two edges of the bigon have the one face `W` on their other sides. As in the shaded
bigon, the stretches `I` (on the edge `sbE₁`) and `J` (on the edge `sbE₂`) are re-hung at the two grafts: the string of
`I` crosses the branch of the corner `P_x` (the crossing `2b`) and the string of each tree of the left side crosses the
branch of the corner `Q_y` (the crossing `2b + 1 + i`). The content of `W` takes the cups of these strings, nested:

* the cup of the string of `I`, placed after the items of `J` (`Record.slPosI`), its pieces nested
  (`slCupWrite`);
* the cups of the strings of the trees of the left side, placed after the side of `2b` that takes the place of `I`
  (`Record.slPosL`), the pieces of all of them nested one in the middle of the other (`Record.sbLeftPieces`).

The expressions of these cups are written after those of the record `R` of the move (`Record.slCupExprs`,
`Record.slCupR`). The record before the box (`Record.slPreBox`) has the program of `R`, these expressions, the vertex
trees after the re-rooting with the new crossings as trees of their own (`Record.sbNewCross`, the inverse passage),
the stretches of the record, and the face `W` holding the content with the cups and reading, through the re-rooting
(`Record.slPreRead`), with `S_u` the white corner of the leaf, `S_h` that of the hub and `ρ` the rest of `W`:

* for the leaf at `x` (`slSide d = false`): `S_u P S_h ρ Q`;
* for the leaf at `y` (`slSide d = true`): `S_u Q S_h ρ P`,

where `P` (`Record.slPreP`) is the near side of `2b`, the items of the trees of the left side and the far sides of
their crossings, the last first, and `Q` (`Record.slPreQ`) is the stretch `J I` with each tree of the left side
replaced by the near side of its crossing, then the far side of `2b`. The closed tree of the leaf reads the first
entries `V` of this reading and its graft part; the other graft reads the rest of `P` and `Q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The expressions of the cups -/

/-- **The nested cups of the pieces `ps` of a string**, written from the address `n` on the content `c` at the letter
`pos`: each cup of a piece placed in the middle of the cups before it. -/
def slNestCups (ws : WordProgram) : List ℕ → ℕ → ℕ → ℕ → List ENode
  | [], _, _, _ => []
  | p :: ps, n, c, pos => .placeCup p c pos :: slNestCups ws ps (n + 1) n (pos + (ws.word p).length)

theorem length_slNestCups (ws : WordProgram) : ∀ (ps : List ℕ) (n c pos : ℕ), (slNestCups ws ps n c pos).length = ps.length
  | [], _, _, _ => rfl
  | _ :: ps, n, _, pos => by simp [slNestCups, length_slNestCups ws ps (n + 1) n]

/-- **The cups of the pieces of a string written after expressions with a content**: the expressions with the cups,
and the content after them (the old content when there are no pieces). -/
def slCupWrite (ws : WordProgram) (ps : List ℕ) (pos : ℕ) (x : List ENode × ℕ) : List ENode × ℕ :=
  (x.1 ++ slNestCups ws ps x.1.length x.2 pos, if ps = [] then x.2 else x.1.length + ps.length - 1)

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (r R : Record) (d : ℕ)

/-- **The letters before the cup of the string of `I`**: after `S_u J` for the leaf at `y`, after the whole rotated
content `S_u I S_h ρ J` for the leaf at `x`. -/
def slPosI : ℕ :=
  if r.graph.slSide d then sbItemsLen R.program (r.slSegU d ++ r.slBs d)
  else sbItemsLen R.program (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ r.slA d)

/-- **The letters before the cups of the strings of the trees of the left side**: after the whole content with the
cup of `I` for the leaf at `y`, after `S_u` and the side of `2b` in the place of `I` for the leaf at `x`. -/
def slPosL : ℕ :=
  if r.graph.slSide d then
    sbItemsLen R.program (r.slSegU d ++ r.slBs d ++ r.slSegR d ++ r.slRho d ++ r.slA d) +
      2 * sbItemsLen R.program (r.slA d)
  else sbItemsLen R.program (r.slSegU d ++ r.slBs d)

/-- **The expressions of the record of the move with the cups**, and the content of `W` after the cups. -/
def slCupExprs : List ENode × ℕ :=
  slCupWrite R.program (r.sbLeftPieces d) (r.slPosL R d)
    (slCupWrite R.program (r.sbIPieces d) (r.slPosI R d) (R.exprs, (r.slRf₂ ops d).2.node))

/-- The record of the move with the expressions of the cups. -/
def slCupR : Record := { R with exprs := (r.slCupExprs ops R d).1 }

/-- **The block `P`**: the near side of `2b`, the items of the trees of the left side, the far sides of their
crossings, the last first. -/
def slPreP : List RItem :=
  r.sbSide2b d false ++ r.sbLeftItems d ++ sbStretchFar (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1

/-- **The block `Q`**: the stretch `J I` with each tree of the left side replaced by the near side of its crossing,
then the far side of `2b`. -/
def slPreQ : List RItem :=
  sbStretchNear (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 ++ r.sbSide2b d true

/-- **The reading of `W` before the box**, through the re-rooting: `S_u P S_h ρ Q` for the leaf at `x`, `S_u Q S_h ρ P`
for the leaf at `y`. -/
def slPreRead : List RItem :=
  (r.slSegU d ++ (if r.graph.slSide d then r.slPreQ d else r.slPreP d) ++ r.slSegR d ++ r.slRho d ++
    (if r.graph.slSide d then r.slPreP d else r.slPreQ d)).map (relabel r.sbKeyBound (r.sbRrKeys d))

/-- **The record before the box**: the program of the move, its expressions with the cups, the vertex trees after the
re-rooting with the new crossings, the stretches of the record, and the face `W` holding the content with the cups and
reading `Record.slPreRead`; the other faces as at the start of the row. -/
def slPreBox : Record :=
  { r.slRrE (r.slCupR ops R d) d with
    vertexTrees := r.sbRrTrees d ++ r.sbNewCross d
    faces := (r.slRrE (r.slCupR ops R d) d).faces.set (Section14Record.faceOf r (r.graph.L d))
      ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1, [r.slPreRead d], (r.slCupExprs ops R d).2) }

theorem slPreBox_program : (r.slPreBox ops R d).program = R.program := rfl
theorem slPreBox_exprs : (r.slPreBox ops R d).exprs = (r.slCupExprs ops R d).1 := rfl
theorem slPreBox_stretches : (r.slPreBox ops R d).stretches = r.stretches := rfl
theorem slPreBox_vertexTrees : (r.slPreBox ops R d).vertexTrees = r.sbRrTrees d ++ r.sbNewCross d := rfl

theorem slPreBox_faces_length : (r.slPreBox ops R d).faces.length = r.faces.length := by
  simp [slPreBox, Record.slRrE, Record.slRr]

theorem slPreBox_getD_W (hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) :
    (r.slPreBox ops R d).faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0) =
      ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1, [r.slPreRead d], (r.slCupExprs ops R d).2) := by
  show ((r.slRrE (r.slCupR ops R d) d).faces.set _ _).getD _ ([], [], 0) = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa [Record.slRrE, Record.slRr] using hW)]; rfl

theorem slPreBox_reading_W (hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) :
    Record.faceReading ((r.slPreBox ops R d).faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) = r.slPreRead d := by
  rw [slPreBox_getD_W ops r R d hW, faceReading_single]

theorem slPreBox_content_W (hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) :
    Record.faceContent (r.slPreBox ops R d) (Section14Record.faceOf r (r.graph.L d)) = (r.slCupExprs ops R d).2 := by
  unfold Record.faceContent; rw [slPreBox_getD_W ops r R d hW]

theorem slPreBox_getD_O {f : ℕ} (hf : f ≠ Section14Record.faceOf r (r.graph.L d)) :
    (r.slPreBox ops R d).faces.getD f ([], [], 0) = (r.slRrE R d).faces.getD f ([], [], 0) := by
  show ((r.slRrE (r.slCupR ops R d) d).faces.set _ _).getD f ([], [], 0) = _
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (Ne.symm hf)]; rfl

/-- **The reading of `W` before the box for the leaf at `x`**: `S_u P S_h ρ Q`. -/
theorem slPreRead_x (hs : r.graph.slSide d = false) :
    r.slPreRead d = (r.slSegU d ++ r.slPreP d ++ r.slSegR d ++ r.slRho d ++ r.slPreQ d).map
      (relabel r.sbKeyBound (r.sbRrKeys d)) := by
  simp [slPreRead, hs]

/-- **The reading of `W` before the box for the leaf at `y`**: `S_u Q S_h ρ P`. -/
theorem slPreRead_y (hs : r.graph.slSide d = true) :
    r.slPreRead d = (r.slSegU d ++ r.slPreQ d ++ r.slSegR d ++ r.slRho d ++ r.slPreP d).map
      (relabel r.sbKeyBound (r.sbRrKeys d)) := by
  simp [slPreRead, hs]

end Record

end SymPlGH.Paper.Section14Record
