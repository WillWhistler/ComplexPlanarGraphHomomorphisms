module

public import SymPlGH.Problem.Ribbon.RibbonWholeSupport
public import SymPlGH.Problem.Ribbon.RibbonCapContacts
public import SymPlGH.Problem.Ribbon.RibbonOutlineDrawing
public import SymPlGH.Problem.Ordered.OrderedCapRows
public import PlanarHom.PlanarEdgeOperations
/-!
# The numbered frontier pieces of the original ribbon

The cap readings determine all remaining vertex pieces. Exposed
pieces never meet the working rim, so each whole piece lies either
inside the working disk or outside it.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set Kasteleyn unitInterval

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
variable {R : E → Set Plane}

/-- The same numbered vertex-piece and strip-side addresses as the
outline drawing uses. -/
abbrev RibbonPiece (m : V → ℕ) (E : Type) :=
  (Σ v, Fin (m v*2+1)) ⊕ (E × Bool)

/-- One literal piece of the measured vertex row or strip. -/
def ribbonMeasuredPiece (S : ∀ e, ExactDrawingEdgeStrip C e (R e))
    (m : V → ℕ) (base : V → Circle) (time : ∀ v, Fin (m v*2) → I)
    (ordered : ∀ v, StrictMono (time v)) (inside : ∀ v i, Inside (time v i)) :
    RibbonPiece m E → C(I,Plane) :=
  Sum.elim (fun j => (roundRimCutDrawing (C j.1).chart (base j.1) (time j.1) (ordered j.1)
    (inside j.1)).curve ⟨(),j.2⟩) (fun s => (S s.1).sideArc s.2)

end PlanarHom.MultiGraph.PlaneDrawing
