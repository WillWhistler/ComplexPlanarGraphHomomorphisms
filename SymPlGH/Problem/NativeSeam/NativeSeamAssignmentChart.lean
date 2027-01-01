module

public import SymPlGH.Problem.NativeSeam.NativeSeamNumberedLayout
public import SymPlGH.Problem.Native.NativeRailAssignmentChart

/-!
# Separate shared and private colours in the written sewing

Each named seam receives one colour. The other vertices are
read from the private assignment of their original piece. The
chart uses the exact vertex numbers of the public roster.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {C Wire : Type} {Port : C → Type}
    (A : NativeSeamGraph P Port Wire)

/-- The wires on a shore. -/
abbrev TypedWire (side : Bool) := {w : Wire // A.side w = side}
/-- The private vertices of a coupon on a shore. -/
abbrev TypedPrivate (side : Bool) (c : C) := {v : A.Private c // shoreSide v.val = side}

/-- The two possible kinds of vertex remain distinct on each shore. -/
def shoreSplit (side : Bool) :
    (A.TypedWire side ⊕ ((c : C) × A.TypedPrivate side c)) ≃ {v : A.Vertex // A.vertexSide v = side} where
  toFun
    | .inl w => ⟨.inl w.val,w.property⟩
    | .inr ⟨c,v⟩ => ⟨.inr ⟨c,v.val⟩,v.property⟩
  invFun
    | ⟨.inl w,hw⟩ => .inl ⟨w,hw⟩
    | ⟨.inr ⟨c,v⟩,hv⟩ => .inr ⟨c,⟨v,hv⟩⟩
  left_inv := by rintro (w | ⟨c,v⟩) <;> rfl
  right_inv := by rintro ⟨(w | ⟨c,v⟩),h⟩ <;> rfl

/-- A colouring of the wires. -/
abbrev SharedAssignment := (A.TypedWire false → Fin l) × (A.TypedWire true → Fin r)
/-- A colouring of the private vertices of a coupon. -/
abbrev PrivateAssignment (c : C) :=
  (A.TypedPrivate false c → Fin l) × (A.TypedPrivate true c → Fin r)

variable [Fintype C] [Fintype Wire]

def leftNumbers := (A.shoreSplit false).trans A.occurrence.leftNumber
def rightNumbers := (A.shoreSplit true).trans A.occurrence.rightNumber

/-- A colouring of the numbered layout. -/
abbrev NumberedAssignment :=
  (Fin A.numberedLayout.graph.leftVertices → Fin l) × (Fin A.numberedLayout.graph.rightVertices → Fin r)

/-- A numbered colouring is a wire colouring with private colourings. -/
def numberedColourChart :
    A.NumberedAssignment ≃ A.SharedAssignment × ((c : C) → A.PrivateAssignment c) :=
  NativeRailPlacement.numberedAssignmentChart (A.leftNumbers) (A.rightNumbers)

/-- The exact left number of a vertex at one original piece. -/
def leftAddress (c : C) (u : Fin (A.input c).graph.val.leftVertices) :
    Fin A.numberedLayout.graph.leftVertices :=
  A.occurrence.leftNumber ⟨A.vertex c (.inl u),A.vertex_side c (.inl u)⟩

/-- The exact right number of a vertex at one original piece. -/
def rightAddress (c : C) (u : Fin (A.input c).graph.val.rightVertices) :
    Fin A.numberedLayout.graph.rightVertices :=
  A.occurrence.rightNumber ⟨A.vertex c (.inr u),A.vertex_side c (.inr u)⟩

/-- The numbered colour chart gives a left wire the colour assigned to its left number. -/
@[simp] theorem chart_leftWire (a : A.NumberedAssignment) (w : A.TypedWire false) :
    (A.numberedColourChart a).1.1 w =
      a.1 (A.occurrence.leftNumber ⟨.inl w.val,w.property⟩) := rfl

/-- The numbered colour chart gives a right wire the colour assigned to its right number. -/
@[simp] theorem chart_rightWire (a : A.NumberedAssignment) (w : A.TypedWire true) :
    (A.numberedColourChart a).1.2 w =
      a.2 (A.occurrence.rightNumber ⟨.inl w.val,w.property⟩) := rfl

/-- The numbered colour chart gives a left private vertex the colour assigned to its left number. -/
@[simp] theorem chart_leftPrivate (a : A.NumberedAssignment) (c : C) (v : A.TypedPrivate false c) :
    ((A.numberedColourChart a).2 c).1 v =
      a.1 (A.occurrence.leftNumber ⟨.inr ⟨c,v.val⟩,v.property⟩) := rfl

/-- The numbered colour chart gives a right private vertex the colour assigned to its right number. -/
@[simp] theorem chart_rightPrivate (a : A.NumberedAssignment) (c : C) (v : A.TypedPrivate true c) :
    ((A.numberedColourChart a).2 c).2 v =
      a.2 (A.occurrence.rightNumber ⟨.inr ⟨c,v.val⟩,v.property⟩) := rfl

end SymPlGH.TwoSorted.NativeSeamGraph
