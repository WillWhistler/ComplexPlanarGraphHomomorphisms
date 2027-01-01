module

public import SymPlGH.Problem.Native.NativeLiveCornerIncidence
public import SymPlGH.Problem.NativeSeam.NativeSeamRegionReplacement
public import SymPlGH.Problem.Chronological.ChronologicalSurvivingCorners
public import SymPlGH.Problem.Projected.ProjectedHostPlacedCycle

/-!
# Transport retained physical corners through a native replacement

The next cut uses the original dart of each surviving corner. Its
untouched COPY coordinate and the retained portions of its arms keep
their measured points in the same drawing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.RegionReplacement

open PlanarHom MultiGraph Kasteleyn unitInterval RibbonDrawing Set
open SymPlGH.Record

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire Y E : Type} {Port : C → Type} {NewPort : Y → Type}
  {A : NativeSeamPlacement R Port Wire} {selected : Set C} {clip : Option (A.ExteriorClip selected)}
  (patch : RegionReplacement A selected NewPort E clip)

local notation "Inserted" => Set.range (Sum.inr : Y → {s : C // s ∉ selected} ⊕ Y)

/-- A connector may meet a replaced tile. A private edge must
stay in one of the retained tiles. -/
def _root_.SymPlGH.TwoSorted.NativeSeamPlacement.DirectedInterval.PrivateOutside
    (path : A.DirectedInterval) (sites : Set C) : Prop :=
  ∀ e, path.dart.1 = .inl e → e.1 ∉ sites

/-- The COPY's incident site and every private edge in its arms
lie outside the named collection of tiles. -/
def _root_.SymPlGH.TwoSorted.NativeSeamPlacement.HostCornerIncidence.PrivateOutside
    {mark : LiveHostProjectorMark} (corner : A.HostCornerIncidence mark) (sites : Set C) : Prop :=
  A.incidentSite corner.copy ∉ sites ∧ ∀ j i, ((corner.arm j).pieces i).PrivateOutside sites

def retainedClock (w : A.ExteriorWire selected) (forward : Bool) (t : I) : I :=
  if forward then ExteriorClip.originalTime clip w t
  else unitInterval.symm (ExteriorClip.originalTime clip w (unitInterval.symm t))

/-- Both endpoints of the old directed interval survive in the
retained part of its wire, or its whole private tile survives. -/
def _root_.SymPlGH.TwoSorted.NativeSeamPlacement.DirectedInterval.FitsExterior
    (path : A.DirectedInterval) (clip : Option (A.ExteriorClip selected)) : Prop :=
  match path.dart.1 with
  | .inl edge => edge.1 ∉ selected
  | .inr wire => ∃ w : A.ExteriorWire selected, w.val = wire ∧
      path.start ∈ range (retainedClock w (clip := clip) path.dart.2) ∧
      path.finish ∈ range (retainedClock w (clip := clip) path.dart.2)

/-- The entire named corner survives the selected cut. -/
def _root_.SymPlGH.TwoSorted.NativeSeamPlacement.HostCornerIncidence.FitsExterior
    {mark : LiveHostProjectorMark} (old : A.HostCornerIncidence mark)
    (clip : Option (A.ExteriorClip selected)) : Prop :=
  A.incidentSite old.copy ∉ selected ∧ ∀ j i, ((old.arm j).pieces i).FitsExterior clip

end SymPlGH.TwoSorted.NativeSeamPlacement.RegionReplacement

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {X Wire Y E : Type} {Port : X → Type} {NewPort : Y → Type}
  {A : NativeSeamPlacement R Port Wire} {selected : Set X} {clip : Option (A.ExteriorClip selected)}
  (patch : NativeSeamPlacement.RegionReplacement A selected NewPort E clip)

private abbrev Input (R : ResiduePalette P) := FieldedEvenEdgefulInput R
private abbrev source (x : Input R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
