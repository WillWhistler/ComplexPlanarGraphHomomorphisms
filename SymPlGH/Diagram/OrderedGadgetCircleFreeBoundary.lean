module

public import SymPlGH.Diagram.OrderedGadgetPairGlue
public import SymPlGH.Diagram.OrderedGadgetHorizontal
public import SymPlGH.Bridge.Challenge.ChallengePaletteBoundaryDisjoint

/-!
# Vertex-ended boundaries and exact free-circle counts

A boundary strand is vertex-ended when its other flag belongs to a
physical vertex. Juxtaposition preserves this property, and gluing any
two such boundaries cannot create a free circle. This narrow invariant is
independent of palettes and is useful for explicit gadget construction.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

/-- Every exposed wire ends at a physical vertex. -/
def BoundaryVertexEnded (code : ShapeCode) : Prop :=
  ∀ boundary : Fin code.boundaryCount,
    ∃ (vertex : Fin code.vertexCount)
      (port : Fin (code.arity vertex)),
      code.pairing (code.boundaryFlag boundary) =
        code.portFlag vertex port

private def dummyLabelled (code : ShapeCode) :
    LabelledCode (fun _ => Bool × ℕ) :=
  ⟨code, fun _ => (false, 0)⟩

/-- Juxtaposing two vertex-ended shapes retains vertex ends on every
exposed strand. -/
theorem BoundaryVertexEnded.disjointUnion
    (first second : ShapeCode)
    (hfirst : first.BoundaryVertexEnded)
    (hsecond : second.BoundaryVertexEnded) :
    (first.disjointUnion second).BoundaryVertexEnded := by
  have hfirstDummy : SymPlGH.Bridge.BoundaryColoured
      (dummyLabelled first) (fun _ => false) := by
    intro boundary
    obtain ⟨vertex, port, hpair⟩ := hfirst boundary
    exact ⟨vertex, port, hpair, rfl⟩
  have hsecondDummy : SymPlGH.Bridge.BoundaryColoured
      (dummyLabelled second) (fun _ => false) := by
    intro boundary
    obtain ⟨vertex, port, hpair⟩ := hsecond boundary
    exact ⟨vertex, port, hpair, rfl⟩
  have h := SymPlGH.Bridge.BoundaryColoured.disjointUnionDependent
    (dummyLabelled first) (dummyLabelled second)
    (fun _ => false) (fun _ => false)
    hfirstDummy hsecondDummy
  intro boundary
  obtain ⟨vertex, port, hpair, _⟩ := h boundary
  exact ⟨vertex, port, hpair⟩

/-- Joining two vertex-ended boundaries retains the property on every
surviving boundary. -/
theorem BoundaryVertexEnded.gluePair
    (code : ShapeCode) (hwell : code.WellFormed)
    (hended : code.BoundaryVertexEnded)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (code.gluePair hwell first second hdistinct).BoundaryVertexEnded := by
  intro boundary
  let old :=
    ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
      first second hdistinct).symm boundary).val
  have hfirst : code.BoundaryEndColour
      (fun _ => false) first false := by
    obtain ⟨vertex, port, hpair⟩ := hended first
    exact ⟨vertex, port, hpair, rfl⟩
  have hold : code.BoundaryEndColour
      (fun _ => false) old false := by
    obtain ⟨vertex, port, hpair⟩ := hended old
    exact ⟨vertex, port, hpair, rfl⟩
  obtain ⟨vertex, port, hpair, _⟩ :=
    code.gluePair_boundaryEndColour_surviving hwell
      (fun _ => false) first second hdistinct
      false false hfirst boundary hold
  exact ⟨vertex, port, hpair⟩

/-- A pair glue of vertex-ended boundaries creates no free circle. -/
theorem BoundaryVertexEnded.gluePair_circles
    (code : ShapeCode) (hwell : code.WellFormed)
    (hended : code.BoundaryVertexEnded)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (code.gluePair hwell first second hdistinct).circles =
      code.circles := by
  obtain ⟨vertex, port, hpair⟩ := hended first
  have hneq : code.pairing (code.boundaryFlag first) ≠
      code.boundaryFlag second := by
    intro hclosed
    have hport : code.portFlag vertex port =
        code.boundaryFlag second := hpair.symm.trans hclosed
    have hattach := congrArg code.attach hport
    rw [hwell.attach_portFlag, hwell.attach_boundaryFlag] at hattach
    cases hattach
  rw [ShapeCode.gluePair_circles, ite_eq_right hneq]

end SymPlGH.Diagram.ShapeCode

namespace SymPlGH.Diagram.OrderedGadget

open SymPlGH.Diagram

/-- Reindexing only the typed port count leaves the physical boundary
and circle counter unchanged. -/
theorem castPortCount_boundaryVertexEnded
    {R : Type} {d m n : ℕ} (hcount : m = n)
    (gadget : OrderedGadget R d m)
    (hended : gadget.shape.BoundaryVertexEnded) :
    (gadget.castPortCount hcount).shape.BoundaryVertexEnded := by
  cases hcount
  exact hended

/-- Casting the port count does not change the number of free circles. -/
theorem castPortCount_circles
    {R : Type} {d m n : ℕ} (hcount : m = n)
    (gadget : OrderedGadget R d m) :
    (gadget.castPortCount hcount).shape.circles =
      gadget.shape.circles := by
  cases hcount
  rfl

/-- The juxtaposition of two vertex-ended gadgets is vertex ended. -/
theorem juxtapose_boundaryVertexEnded
    {R : Type} {d m n : ℕ}
    (first : OrderedGadget R d m)
    (second : OrderedGadget R d n)
    (hfirst : first.shape.BoundaryVertexEnded)
    (hsecond : second.shape.BoundaryVertexEnded) :
    (first.juxtapose second).shape.BoundaryVertexEnded :=
  hfirst.disjointUnion first.shape second.shape hsecond

/-- The free circles of a juxtaposition are those of the two gadgets. -/
theorem juxtapose_circles
    {R : Type} {d m n : ℕ}
    (first : OrderedGadget R d m)
    (second : OrderedGadget R d n) :
    (first.juxtapose second).shape.circles =
      first.shape.circles + second.shape.circles := rfl

/-- Closing a pair of ports of a vertex-ended gadget gives a vertex-ended gadget. -/
theorem closePair_boundaryVertexEnded
    {R : Type} {d n : ℕ}
    (gadget : OrderedGadget R d n)
    (hended : gadget.shape.BoundaryVertexEnded)
    (first second : Fin n) (hdistinct : first ≠ second) :
    (gadget.closePair first second hdistinct).shape.BoundaryVertexEnded :=
  hended.gluePair gadget.shape gadget.wellFormed
    (gadget.codePort first) (gadget.codePort second)
    (gadget.codePort_ne hdistinct)

/-- Closing a pair of ports of a vertex-ended gadget creates no free circle. -/
theorem closePair_circles_of_boundaryVertexEnded
    {R : Type} {d n : ℕ}
    (gadget : OrderedGadget R d n)
    (hended : gadget.shape.BoundaryVertexEnded)
    (first second : Fin n) (hdistinct : first ≠ second) :
    (gadget.closePair first second hdistinct).shape.circles =
      gadget.shape.circles :=
  hended.gluePair_circles gadget.shape gadget.wellFormed
    (gadget.codePort first) (gadget.codePort second)
    (gadget.codePort_ne hdistinct)

end SymPlGH.Diagram.OrderedGadget
