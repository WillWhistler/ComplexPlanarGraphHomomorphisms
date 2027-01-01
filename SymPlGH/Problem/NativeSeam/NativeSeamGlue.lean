module

public import SymPlGH.Problem.NativeSeam.NativeSeamGraph

/-!
# Assemble compatible drawings of the actual native pieces

Vertices meet precisely at their identified seam addresses.
Interior points of the old curves stay in their own pieces.
The resulting drawing retains every original curve occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSeamGraph

open PlanarHom PlanarHom.MultiGraph
open unitInterval

variable {l r : ℕ} {P : Presentation l r} {C Wire : Type} {Port : C → Type}
variable (A : NativeSeamGraph P Port Wire)

/-- Local drawings of a placed family. The contact test is at the
literal seam addresses, and all edge interiors remain separate. -/
structure CompatibleDrawings where
  piece : ∀ c, PlaneDrawing (A.localGraph c)
  vertex_contact : ∀ c d (x : A.Local c) (y : A.Local d),
    (piece c).point x = (piece d).point y ↔ A.vertex c x = A.vertex d y
  interiors_disjoint : ∀ {c d}, c ≠ d → ∀ (e : A.LocalEdge c) (f : A.LocalEdge d) (s t : I),
    Inside s → Inside t → (piece c).curve e s ≠ (piece d).curve f t
  interiors_avoid_vertices : ∀ {c d}, c ≠ d → ∀ (e : A.LocalEdge c) (s : I),
    Inside s → ∀ (v : A.Local d), (piece c).curve e s ≠ (piece d).point v

variable (cover : ∀ w : Wire, ∃ c p, A.seam c p = w)
variable (drawing : A.CompatibleDrawings)

def NativeSeamGlue.representative (v : A.Vertex) : (c : C) × A.Local c :=
  Classical.choose (A.vertex_surjective cover v)
open NativeSeamGlue

theorem representative_spec (v : A.Vertex) :
    A.vertex (representative A cover v).1 (representative A cover v).2 = v :=
  Classical.choose_spec (A.vertex_surjective cover v)

def sewnPoint (v : A.Vertex) : Plane :=
  let rep := representative A cover v
  (drawing.piece rep.1).point rep.2

theorem sewnPoint_at (c : C) (v : A.Local c) :
    sewnPoint A cover drawing (A.vertex c v) = (drawing.piece c).point v :=
  (drawing.vertex_contact _ c _ v).mpr (representative_spec A cover (A.vertex c v))

/-- A concrete plane drawing from the compatible local collars.
Its curves are the original curves, indexed by the same occurrences. -/
def sewDrawing : PlaneDrawing A.graph where
  point := sewnPoint A cover drawing
  point_injective := by
    intro u v same
    have contacts := (drawing.vertex_contact (representative A cover u).1 (representative A cover v).1
      (representative A cover u).2 (representative A cover v).2).mp same
    exact (representative_spec A cover u).symm.trans (contacts.trans (representative_spec A cover v))
  curve e := (drawing.piece e.1).curve e.2
  curve_zero e := ((drawing.piece e.1).curve_zero e.2).trans
    (sewnPoint_at A cover drawing e.1 ((A.localGraph e.1).src e.2)).symm
  curve_one e := ((drawing.piece e.1).curve_one e.2).trans
    (sewnPoint_at A cover drawing e.1 ((A.localGraph e.1).dst e.2)).symm
  interior_injective := by
    rintro ⟨c,e⟩ ⟨d,f⟩ s t insideS insideT contact
    by_cases same : c = d
    · subst d
      obtain ⟨edges,time⟩ := (drawing.piece c).interior_injective e f s t insideS insideT contact
      exact ⟨congrArg (Sigma.mk c) edges,time⟩
    · exact False.elim (drawing.interiors_disjoint same e f s t insideS insideT contact)
  interior_avoids := by
    rintro ⟨c,e⟩ s inside v contact
    let rep := representative A cover v
    have atPoint : (drawing.piece c).curve e s = (drawing.piece rep.1).point rep.2 := contact
    by_cases same : c = rep.1
    · subst c
      exact (drawing.piece rep.1).interior_avoids e s inside rep.2 atPoint
    · exact drawing.interiors_avoid_vertices same e s inside rep.2 atPoint

/-- The sewn drawing places each vertex as its piece drawing does. -/
@[simp] theorem sewDrawing_point (c : C) (v : A.Local c) :
    (A.sewDrawing cover drawing).point (A.vertex c v) = (drawing.piece c).point v :=
  sewnPoint_at A cover drawing c v

/-- The sewn drawing draws each edge as its piece drawing does. -/
@[simp] theorem sewDrawing_curve (e : A.Edge) :
    (A.sewDrawing cover drawing).curve e = (drawing.piece e.1).curve e.2 := rfl

variable [Fintype C] [Fintype Wire]

/-- The same proof certifies the exact numbered original-palette
graph as a public plane input. -/
def sewnPlaneInput : PlaneInput :=
  A.numberedPlaneInput (A.sewDrawing cover drawing)

/-- The sewn plane input has the numbered graph. -/
@[simp] theorem sewnPlaneInput_val :
    (A.sewnPlaneInput cover drawing).val = A.numberedGraph := rfl

end SymPlGH.TwoSorted.NativeSeamGraph
