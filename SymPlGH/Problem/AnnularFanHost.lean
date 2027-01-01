module

public import SymPlGH.Problem.AnnularFanDrawing
public import SymPlGH.Problem.Ordered.OrderedGraphDrawing
public import PlanarHom.PlaneDrawingCircleCutToHalfPlane
public import PlanarHom.PlanarFaces

/-!
# Attaching the annular rails to a host tensor

Compress the host into the inner disk and identify its ordered
ports with the innermost spokes. The outer gap gives a disk cut
at which both fan terminals lie on the axis.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.IsingProbes.AnnularFan

open PlanarHom PlanarHom.MultiGraph PlanarHom.HardcoreLogicGadgets
open PlanarHom.RadialPottsAssemblyGeometry unitInterval
open scoped «Real»

variable {n : ℕ} {V E : Type} {G : MultiGraph (Fin n ⊕ V) E}

/-- The host and frame graph share only their named leg vertices. -/
def withHost (G : MultiGraph (Fin n ⊕ V) E) (h : ℕ) :=
  glueTwoPrivateAtBoundary G (graph n h)

/-- Each terminal keeps its own numbered spoke site in the glued graph. -/
def output (n h : ℕ) (right : Bool) : Fin n ⊕ (V ⊕ Site n h) :=
  .inr (.inr (terminalSite n h right))

end SymPlGH.IsingProbes.AnnularFan
