module

public import SymPlGH.Problem.Ribbon.RibbonPairedCapRows
public import SymPlGH.Problem.Ribbon.RibbonWholeSupport
public import SymPlGH.Problem.Original.OriginalEdgeCore
public import SymPlGH.Problem.RadialDirectionScale
public import SymPlGH.Problem.VertexRimComparison
public import SymPlGH.Problem.RimVertexHalfDisks
public import SymPlGH.Problem.PairedOriginalEdgeStrips
public import SymPlGH.Problem.OrientedCycleDisk
public import SymPlGH.Problem.Arc.ArcSweepHalfWindow
public import SymPlGH.Problem.RoundRimArcCoordinates
public import SymPlGH.Problem.RoundRimPieceComparison
public import SymPlGH.Problem.Ribbon.RibbonStripBoundaryPaths
public import SymPlGH.Problem.Ribbon.RibbonMeasuredFrontier
public import SymPlGH.Problem.Ribbon.RibbonCapContacts
public import SymPlGH.Problem.Ribbon.RibbonOutlineDrawing
public import SymPlGH.Problem.RoundDiskChord
public import SymPlGH.Problem.RedexDiskGluing
public import SymPlGH.Problem.Measured.MeasuredJordanArcPath
public import SymPlGH.Problem.RedexDiskCrosscutGluing
public import SymPlGH.Problem.ProperDiskArcSides
public import SymPlGH.Problem.CompactCollarWindow
public import SymPlGH.Problem.Body.BodyMeasuredPortRoster

/-!
# The distinct ordered lead sites of a swept region

Replace the rim around each contact centre by the appropriate
arc of its exact vertex disk. Different leads at one transport
coupon keep their different original directed occurrences.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {U : V → Set Plane} (plates : ∀ v, ExactDrawingVertexDisk D v (U v))

/-- A lead is a nonrim occurrence leaving its original contact
site into the working disk. Two leads can have the same site. -/
abbrev SweptRimLead (D : PlaneDrawing G) (W : Plane ≃ₜ Plane) (rim : Set E) :=
  {d : Dart E // D.point (G.dartPair d).1 ∈ frontier (homeomorphicClosedDisk W) ∧ d.1 ∉ rim}

/-- The shortened boundary distinguishes all retained directed
names, even if their old contact coordinates agree. -/
def sweptRimLeadPoint (W : Plane ≃ₜ Plane) (rim : Set E) : D.SweptRimLead W rim ↪ Plane :=
  ⟨fun d => originalDartCutPoint plates d.val,
    fun _ _ same => Subtype.ext (originalDartCutPoint_injective plates same)⟩

end PlanarHom.MultiGraph.PlaneDrawing
