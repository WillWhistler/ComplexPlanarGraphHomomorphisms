module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvSpot
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRot

/-!
# The unshaded bigon on records: what the contents of the visit leave alone (Theorem 14.10, `The diagram`)

The operations on the contents of the faces in the visit (cups placed, rotations by items) change only the program
and the expressions, by appending, the forms, and the contents of the faces: the dart code, the trees, the
stretches, the exponent and the darts and readings of the faces are kept (`Record.ShapeKept`). So the record after
the visit has the trees, the stretches and the readings of `WBVisitKeys.visitBase`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The record `s'` keeps the shape of `s`**: the same dart code, trees, stretches, exponent and darts and readings
of the faces, the program and the expressions extended. -/
structure Record.ShapeKept (s s' : Record) : Prop where
  graph : s'.graph = s.graph
  vertexTrees : s'.vertexTrees = s.vertexTrees
  stretches : s'.stretches = s.stretches
  q : s'.q = s.q
  shape : s'.faces.map (fun f => (f.1, f.2.1)) = s.faces.map (fun f => (f.1, f.2.1))
  program : ∃ more : WordProgram, s'.program = s.program ++ more
  exprs : ∃ new : List ENode, s'.exprs = s.exprs ++ new

namespace Record.ShapeKept

theorem refl (s : Record) : s.ShapeKept s := ⟨rfl, rfl, rfl, rfl, rfl, ⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem trans {s s' s'' : Record} (h : s.ShapeKept s') (h' : s'.ShapeKept s'') : s.ShapeKept s'' := by
  obtain ⟨m₁, e₁⟩ := h.program
  obtain ⟨m₂, e₂⟩ := h'.program
  obtain ⟨n₁, f₁⟩ := h.exprs
  obtain ⟨n₂, f₂⟩ := h'.exprs
  exact ⟨h'.graph.trans h.graph, h'.vertexTrees.trans h.vertexTrees, h'.stretches.trans h.stretches, h'.q.trans h.q,
    h'.shape.trans h.shape, ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩,
    ⟨n₁ ++ n₂, by rw [f₂, f₁, List.append_assoc]⟩⟩

theorem length_faces {s s' : Record} (h : s.ShapeKept s') : s'.faces.length = s.faces.length := by
  have := congrArg List.length h.shape
  simpa using this

end Record.ShapeKept

section Ops

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem Record.shapeKept_pushWord (s : Record) (n : WordNode ℕ ℕ) : s.ShapeKept (s.pushWord n) :=
  ⟨rfl, rfl, rfl, rfl, rfl, ⟨[n], rfl⟩, ⟨[], by simp⟩⟩

theorem Record.shapeKept_pushExprs : ∀ (s : Record) (es : List ENode), s.ShapeKept (s.pushExprs es)
  | s, [] => Record.ShapeKept.refl s
  | s, e :: es => (show s.ShapeKept (s.pushExpr e) from
      ⟨rfl, rfl, rfl, rfl, rfl, ⟨[], by simp [Record.pushExpr]⟩, ⟨[e], rfl⟩⟩).trans
        (Record.shapeKept_pushExprs (s.pushExpr e) es)

theorem Record.shapeKept_setContent (s : Record) (fi c : ℕ) : s.ShapeKept (s.setContent fi c) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ⟨[], by simp [Record.setContent]⟩, ⟨[], by simp [Record.setContent]⟩⟩
  show (s.faces.modify fi _).map _ = _
  apply List.ext_getElem (by simp)
  intro j h₁ h₂
  simp only [List.getElem_map, List.getElem_modify]
  split <;> rfl

theorem Record.shapeKept_setForm (s : Record) (c : ℕ) (g : BVForm) : s.ShapeKept (s.setForm c g) :=
  ⟨rfl, rfl, rfl, rfl, rfl, ⟨[], by simp [Record.setForm]⟩, ⟨[], by simp [Record.setForm]⟩⟩

theorem Record.shapeKept_cupFace (s : Record) (P fi pos : ℕ) : s.ShapeKept (s.cupFace P fi pos) := by
  unfold Record.cupFace
  split
  · exact Record.ShapeKept.refl s
  · exact ((s.shapeKept_pushExprs _).trans (Record.shapeKept_setContent _ _ _)).trans (Record.shapeKept_setForm _ _ _)

theorem Record.shapeKept_rotFace (s : Record) (ops : KitFormOps K Kt letters bank Gen) (fi p k : ℕ) :
    s.ShapeKept (s.rotFace ops fi p k) := by
  unfold Record.rotFace
  split
  · exact Record.ShapeKept.refl s
  · exact ((s.shapeKept_pushExprs _).trans (Record.shapeKept_setContent _ _ _)).trans (Record.shapeKept_setForm _ _ _)

theorem Record.shapeKept_rotItemFace (s : Record) (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) :
    ∀ it : Item, s.ShapeKept (s.rotItemFace ops fi it)
  | .node p true => s.shapeKept_rotFace ops fi p _
  | .node p false => (s.shapeKept_pushWord _).trans (Record.shapeKept_rotFace _ ops fi _ _)
  | .wire a => (s.shapeKept_pushWord _).trans (Record.shapeKept_rotFace _ ops fi _ _)

theorem Record.shapeKept_rotItems (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) :
    ∀ (its : List Item) (s : Record), s.ShapeKept (Record.rotItems ops fi its s)
  | [], s => Record.ShapeKept.refl s
  | it :: its, s => (s.shapeKept_rotItemFace ops fi it).trans (Record.shapeKept_rotItems ops fi its _)

theorem Record.shapeKept_cupsAt (P fi : ℕ) : ∀ (ps : List ℕ) (s : Record), s.ShapeKept (Record.cupsAt P fi ps s)
  | [], s => Record.ShapeKept.refl s
  | pos :: ps, s => (s.shapeKept_cupFace P fi pos).trans (Record.shapeKept_cupsAt P fi ps _)

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

theorem shapeKept_contentStep (ops : KitFormOps K Kt letters bank Gen) (fi : ℕ) (s : Record) :
    s.ShapeKept (V.contentStep r ops fi s) := by
  unfold contentStep
  simp only
  split
  · exact ((Record.shapeKept_rotItems ops fi _ s).trans (Record.shapeKept_cupsAt _ fi _ _)).trans
      (Record.shapeKept_rotItemFace _ ops fi _)
  · exact (Record.shapeKept_rotItems ops fi _ s).trans (Record.shapeKept_cupsAt _ fi _ _)

/-- **The record before the contents of the visit**: the vertex trees, the stretches and the readings after the
visit. -/
def visitBase : Record :=
  { r with
    vertexTrees := r.vertexTrees.map (V.vertexTree r)
    stretches := r.stretches.map (V.stretchAfter r)
    faces := r.faces.map (V.faceAfter r) }

theorem shapeKept_fold (ops : KitFormOps K Kt letters bank Gen) :
    ∀ (l : List ℕ) (s : Record), s.ShapeKept (l.foldl (fun s fi => V.contentStep (K := K) r ops fi s) s)
  | [], s => Record.ShapeKept.refl s
  | fi :: l, s => (V.shapeKept_contentStep r ops fi s).trans (shapeKept_fold ops l _)

theorem visitRecord_eq (ops : KitFormOps K Kt letters bank Gen) :
    V.visitRecord r ops = (List.range r.faces.length).foldl (fun s fi => V.contentStep (K := K) r ops fi s)
      (V.visitBase r) := rfl

/-- **The record after the visit keeps the shape of `visitBase`.** -/
theorem shapeKept_visitRecord (ops : KitFormOps K Kt letters bank Gen) :
    (V.visitBase r).ShapeKept (V.visitRecord r ops) :=
  V.shapeKept_fold r ops _ _

@[simp] theorem visitBase_graph : (V.visitBase r).graph = r.graph := rfl
@[simp] theorem visitBase_q : (V.visitBase r).q = r.q := rfl
@[simp] theorem visitBase_program : (V.visitBase r).program = r.program := rfl
@[simp] theorem visitBase_exprs : (V.visitBase r).exprs = r.exprs := rfl
@[simp] theorem visitBase_forms : (V.visitBase r).forms = r.forms := rfl
@[simp] theorem visitBase_vertexTrees : (V.visitBase r).vertexTrees = r.vertexTrees.map (V.vertexTree r) := rfl
@[simp] theorem visitBase_stretches : (V.visitBase r).stretches = r.stretches.map (V.stretchAfter r) := rfl
@[simp] theorem visitBase_faces : (V.visitBase r).faces = r.faces.map (V.faceAfter r) := rfl

theorem visitRecord_graph (ops : KitFormOps K Kt letters bank Gen) : (V.visitRecord r ops).graph = r.graph :=
  (V.shapeKept_visitRecord r ops).graph

theorem visitRecord_q (ops : KitFormOps K Kt letters bank Gen) : (V.visitRecord r ops).q = r.q :=
  (V.shapeKept_visitRecord r ops).q

theorem visitRecord_vertexTrees (ops : KitFormOps K Kt letters bank Gen) :
    (V.visitRecord r ops).vertexTrees = r.vertexTrees.map (V.vertexTree r) :=
  (V.shapeKept_visitRecord r ops).vertexTrees

theorem visitRecord_stretches (ops : KitFormOps K Kt letters bank Gen) :
    (V.visitRecord r ops).stretches = r.stretches.map (V.stretchAfter r) :=
  (V.shapeKept_visitRecord r ops).stretches

theorem visitRecord_trees (ops : KitFormOps K Kt letters bank Gen) :
    (V.visitRecord r ops).trees = (V.visitBase r).trees := by
  simp only [Record.trees, V.visitRecord_vertexTrees r ops, V.visitRecord_stretches r ops, visitBase_vertexTrees,
    visitBase_stretches]

theorem visitRecord_rtrees (ops : KitFormOps K Kt letters bank Gen) :
    (V.visitRecord r ops).rtrees = (V.visitBase r).rtrees := by
  simp only [Record.rtrees, V.visitRecord_vertexTrees r ops, V.visitRecord_stretches r ops, visitBase_vertexTrees,
    visitBase_stretches]

theorem visitRecord_shape (ops : KitFormOps K Kt letters bank Gen) :
    (V.visitRecord r ops).faces.map (fun f => (f.1, f.2.1)) =
      (r.faces.map (V.faceAfter r)).map (fun f => (f.1, f.2.1)) :=
  (V.shapeKept_visitRecord r ops).shape

end WBVisitKeys

end Ops

end SymPlGH.Paper.Section14Record
