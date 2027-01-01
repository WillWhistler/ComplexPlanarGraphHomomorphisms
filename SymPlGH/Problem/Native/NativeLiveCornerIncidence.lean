module

public import SymPlGH.Problem.Live.LiveHostCornerAddresses
public import SymPlGH.Problem.NativeSeam.NativeSeamPlacement
public import PlanarHom.RadialPottsAssemblyRibbonMiddle

/-!
# Placed root and host incidences at the current corner names
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph Kasteleyn unitInterval RibbonDrawing
open SymPlGH.Record

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type} (A : NativeSeamPlacement R Port Wire)

/-- An oriented interval of an actual native edge. The edge can lie
inside a placed tile or join two tile sockets. -/
structure DirectedInterval where
  dart : Dart (A.graph.Edge ⊕ Wire)
  start : I
  finish : I
  ordered : start < finish

namespace DirectedInterval

variable {A}

/-- The curve of a directed interval. -/
def curve (path : A.DirectedInterval) : C(I,Plane) :=
  (A.drawing.dartPath path.dart).comp (middleParameter path.start path.finish path.ordered.le)

/-- The full connector in its original root-to-host direction. -/
def connector (w : Wire) : A.DirectedInterval :=
  ⟨(.inr w,true),0,1,zero_lt_one⟩

end DirectedInterval

/-- The tile containing a named vertex of the detached drawing. -/
def incidentSite : A.graph.DetachedVertex → C
  | .inl w => (A.ends.symm w).1
  | .inr p => p.1

/-- One fine arm as consecutive intervals on the same drawing.
Intermediate cuts meet at the actual measured point. -/
structure CornerArm where
  breaks : ℕ
  pieces : Fin (breaks+1) → A.DirectedInterval
  joins : ∀ i : Fin breaks, (pieces i.castSucc).curve 1 = (pieces i.succ).curve 0

namespace CornerArm

variable {A}

end CornerArm

/-- The actual COPY coordinate and ordered arms of a named host
corner. The logical map retains the cyclic contiguity of the marks;
these names read their particular occurrences in the native diagram. -/
structure HostCornerIncidence (mark : LiveHostProjectorMark) where
  copy : A.graph.DetachedVertex
  copyShore : A.graph.vertexSide (A.graph.identify copy) = mark.1
  lanes : ℕ
  occupied : 0 < lanes
  arm : Fin lanes → A.CornerArm

end SymPlGH.TwoSorted.NativeSeamPlacement

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {X Wire : Type} {Port : X → Type} (A : NativeSeamPlacement R Port Wire)
  {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (cut : FieldedCheckerboardCutRead source well step)

/-- Carry the placed arm for each surviving black occurrence,
using its original corner address. -/
abbrev LiveNativeHostCorners :=
  ∀ d : Fin cut.current.dartCount, cut.colour.faceColour d = true →
    A.HostCornerIncidence (originalProjectedHostMark (cut.origin d).val)

end SymPlGH.Record
