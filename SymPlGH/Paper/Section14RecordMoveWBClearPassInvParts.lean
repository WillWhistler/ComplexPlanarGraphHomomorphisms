module

public import SymPlGH.Paper.Section14RecordMoveWBClearPass
public import SymPlGH.Paper.Section14RecordMoveWBPieces
public import SymPlGH.Paper.Section14RecordMoveM2InvRunForms
public import SymPlGH.Paper.Section14RecordMoveM2InvRunScalars
public import SymPlGH.Paper.Section14RecordMoveM2InvRunTrees

/-!
# The parts of the pass of a deleted corner on records (proof of Theorem 14.10, `Clearing`)

The pass of the deleted corner at the dart `k` across the stretch of `L k` (`Record.passRec`) is named here part by
part: the edge `L k` (`Record.passLk`), the darts `a = R (L k)` and `b = L (L k)` (`Record.passA`, `Record.passB`), the
moved stretch (`Record.passFz`), the string of its pieces (`Record.passWy`), the corner (`Record.passCn`), the
crossing directly above the corner leaf (`Record.passFound`), the crossing of the pass (`Record.passPc`: the program,
the key, the node, whether it is new), the trees (`Record.passTree`), the entries (`Record.passE`), the face of `k`
(`Record.passCupFace`), the letter of the cut (`Record.passPos`), the nodes of the pieces (`Record.passPn`) and the
form of the content of the face of `k` (`Record.passForm`); `passRec_of_ne` writes the record after the pass with
them.

`PassSpot r k` collects what the invariants of the record after the pass use of the place of the pass: the darts
`k` and `L k` are darts, `R` is an involution of the darts with `R k ≠ L k` and `a ≠ k`, the edges `R k` and `L k`
lie on shaded faces, the moved stretch has a piece,
the corner leaf of `k` occurs once among the corner leaves of the vertex trees when no crossing lies directly above
it, `k` lies in a face, `b` follows `a` in a face, and the sides of a crossing directly above the corner leaf are read
at the end of the entry of `b` (the near side) and after the stretch items in the entry of `k` (the far side).

The program after the pass extends the old one, refers backwards, has nonempty strings of the listed letters
(`passWs_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

namespace Record

variable (r : Record) (k : ℕ)

/-- The edge after the corner: `L k`. -/
def passLk : ℕ := r.graph.L k

/-- The dart `R (L k)`, whose entry starts with the items of the moved stretch. -/
def passA : ℕ := r.graph.R (r.graph.L k)

/-- The dart `L (L k)`, after `a` in its face. -/
def passB : ℕ := r.graph.L (r.graph.L k)

/-- The moved stretch: the stretch of the edge `L k`. -/
def passFz : List (Bool × RTree) := r.stretchOf (r.graph.L k)

/-- The program with the string of the pieces of the moved stretch, and its node. -/
def passWy : WordProgram × ℕ := writePieces r.program (intervalPieces (r.passFz k))

/-- The name of the corner of `k`. -/
def passCn : ℕ := r.graph.cornerNames.getD k 0

/-- The crossing directly above the corner leaf of `k`, when there is one. -/
def passFound : Option (ℕ × ℕ × Bool) := (r.vertexTrees.map fun v => v.2.cornerCrossing (r.passCn k)).findSome? id

/-- The crossing of the pass: the program, the key, the node, and whether it is new. -/
def passPc : WordProgram × ℕ × ℕ × Bool := passCrossing (r.passWy k).1 (r.passWy k).2 r.keyBound (r.passFound k)

/-- The program after the pass. -/
def passWs : WordProgram := (r.passPc k).1

/-- The key of the crossing of the pass. -/
def passKey : ℕ := (r.passPc k).2.1

/-- The node of the crossing of the pass. -/
def passNode : ℕ := (r.passPc k).2.2.1

/-- Whether the crossing of the pass is new. -/
def passFresh : Bool := (r.passPc k).2.2.2

/-- A tree after the pass. -/
def passTree (t : RTree) : RTree :=
  if r.passFresh k then
    RTree.substCorner (r.passCn k) (.crossing (r.passKey k) (r.passNode k) true (.corner (r.passCn k))) t
  else t.setNode (r.passKey k) (r.passNode k)

/-- The items of the moved stretch. -/
def passMoved : List RItem := intervalItems (r.passFz k)

/-- The items of the stretch of `R k`. -/
def passNR : ℕ := (r.stretchItems (r.graph.R k)).length

/-- The entries of a face after the pass. -/
def passE (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) : List RItem :=
  passEntry (faceItems f) k (r.passA k) (r.passB k) (r.passNR k) (r.passMoved k).length (r.passMoved k)
    (r.passKey k) (r.passNode k) (r.passFresh k) i

/-- The face of `k`. -/
def passCupFace : List ℕ × List (List RItem) × ℕ := (r.faces.find? fun f => decide (k ∈ f.1)).getD ([], [], 0)

/-- The letter at which the cups are placed. -/
def passPos : ℕ :=
  itemLetters (r.passWs k) (((r.passCupFace k).1.drop ((r.passCupFace k).1.idxOf k + 1)).reverse.flatMap
      (r.passE k (r.passCupFace k))) +
    itemLetters (r.passWs k) ((faceItems (r.passCupFace k) k).take (r.passNR k))

/-- The nodes of the pieces of the moved stretch. -/
def passPn : List ℕ := pieceNodes r.program (intervalPieces (r.passFz k))

/-- The base-vector form of the content of the face of `k`. -/
def passForm : BVForm :=
  (r.forms.find? fun fm => fm.node == (r.passCupFace k).2.2).getD
    ⟨(r.passCupFace k).2.2, none, none, (r.passCupFace k).2.2⟩

end Record

/-- **The record after the pass**, by its parts (the moved stretch nonempty). -/
theorem passRec_of_ne (r : Record) (k : ℕ) (h : r.passFz k ≠ []) :
    r.passRec k =
      { graph := r.graph
        vertexTrees := r.vertexTrees.map fun v => (v.1, r.passTree k v.2)
        stretches := moveStretch r.stretches (r.graph.L k) (r.graph.R k)
        faces := r.faces.map fun f =>
          (f.1, f.1.map (r.passE k f), if k ∈ f.1 then cupChainTop (r.passPn k) f.2.2 r.exprs.length else f.2.2)
        program := r.passWs k
        exprs := r.exprs ++ cupChain (r.passWs k) (r.passPn k) (r.passCupFace k).2.2 (r.passPos k) r.exprs.length ++
          cupChain (r.passWs k) (r.passPn k) (r.passForm k).map (r.passPos k) (r.exprs.length + (r.passPn k).length)
        forms := r.forms.filter (fun fm => fm.node ≠ (r.passCupFace k).2.2) ++
          [⟨cupChainTop (r.passPn k) (r.passCupFace k).2.2 r.exprs.length, (r.passForm k).right, (r.passForm k).left,
            cupChainTop (r.passPn k) (r.passForm k).map (r.exprs.length + (r.passPn k).length)⟩]
        q := r.q } := by
  have h' : r.stretchOf (r.graph.L k) ≠ [] := h
  unfold Record.passRec
  simp only [h', ite_false]
  rfl

theorem passRec_of_eq (r : Record) (k : ℕ) (h : r.passFz k = []) : r.passRec k = r := by
  have h' : r.stretchOf (r.graph.L k) = [] := h
  unfold Record.passRec
  simp only [h', ite_true]

section Fields

variable {r : Record} {k : ℕ} (h : r.passFz k ≠ [])
include h

theorem passRec_graph : (r.passRec k).graph = r.graph := by rw [passRec_of_ne r k h]
theorem passRec_q : (r.passRec k).q = r.q := by rw [passRec_of_ne r k h]
theorem passRec_program : (r.passRec k).program = r.passWs k := by rw [passRec_of_ne r k h]
theorem passRec_vertexTrees : (r.passRec k).vertexTrees = r.vertexTrees.map fun v => (v.1, r.passTree k v.2) := by
  rw [passRec_of_ne r k h]
theorem passRec_stretches :
    (r.passRec k).stretches = moveStretch r.stretches (r.graph.L k) (r.graph.R k) := by
  rw [passRec_of_ne r k h]
theorem passRec_faces : (r.passRec k).faces = r.faces.map fun f =>
    (f.1, f.1.map (r.passE k f), if k ∈ f.1 then cupChainTop (r.passPn k) f.2.2 r.exprs.length else f.2.2) := by
  rw [passRec_of_ne r k h]
theorem passRec_exprs : (r.passRec k).exprs =
    r.exprs ++ cupChain (r.passWs k) (r.passPn k) (r.passCupFace k).2.2 (r.passPos k) r.exprs.length ++
      cupChain (r.passWs k) (r.passPn k) (r.passForm k).map (r.passPos k) (r.exprs.length + (r.passPn k).length) := by
  rw [passRec_of_ne r k h]
theorem passRec_forms : (r.passRec k).forms =
    r.forms.filter (fun fm => fm.node ≠ (r.passCupFace k).2.2) ++
      [⟨cupChainTop (r.passPn k) (r.passCupFace k).2.2 r.exprs.length, (r.passForm k).right, (r.passForm k).left,
        cupChainTop (r.passPn k) (r.passForm k).map (r.exprs.length + (r.passPn k).length)⟩] := by
  rw [passRec_of_ne r k h]

end Fields

/-! ## The place of the pass -/

/-- **What the invariants after the pass at `k` use of its place**: the darts `k` and `L k` are darts, `R` is an
involution of the darts with `R k ≠ L k` and `a ≠ k`, the edges `R k` and `L k` lie on shaded faces, the moved
stretch has a piece, the corner leaf of `k` occurs
once among the corner leaves of the vertex trees when no crossing lies directly above it, `k` lies in a face, `b`
follows `a` in a face, and a crossing directly above the corner leaf has its near side at the end of the entry of `b`
and its far side just after the items of the stretch in the entry of `k`. -/
structure PassSpot (r : Record) (k : ℕ) : Prop where
  k_lt : k < r.graph.count
  lk_lt : r.graph.L k < r.graph.count
  R_inv : ∀ i < r.graph.count, r.graph.R i < r.graph.count ∧ r.graph.R (r.graph.R i) = i
  Rk_ne : r.graph.R k ≠ r.graph.L k
  shaded_Rk : r.graph.shaded.getD (r.graph.R k) false = true
  shaded_Lk : r.graph.shaded.getD (r.graph.L k) false = true
  a_ne : r.passA k ≠ k
  pieces_ne : intervalPieces (r.passFz k) ≠ []
  corner_once : r.passFound k = none →
    ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) = 1
  face_k : ∃ f ∈ r.faces, k ∈ f.1
  face_a : ∃ f ∈ r.faces, ∃ pre post : List ℕ, f.1 = pre ++ r.passA k :: r.passB k :: post
  near : ∀ κ p inv, r.passFound k = some (κ, p, inv) →
    ∃ f ∈ r.faces, r.passB k ∈ f.1 ∧ ∃ l, faceItems f (r.passB k) = l ++ [⟨κ, some false, p⟩]
  far : ∀ κ p inv, r.passFound k = some (κ, p, inv) →
    ∃ f ∈ r.faces, k ∈ f.1 ∧ ∃ l, (faceItems f k).drop (r.passNR k) = ⟨κ, some true, p⟩ :: l

theorem PassSpot.fz_ne {r : Record} {k : ℕ} (hs : PassSpot r k) : r.passFz k ≠ [] := by
  intro h
  apply hs.pieces_ne
  rw [h]; rfl

end SymPlGH.Paper.Section14Record
