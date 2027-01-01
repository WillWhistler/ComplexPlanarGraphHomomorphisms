module

public import SymPlGH.Problem.Swept.SweptWindowOriginalDrawing
public import SymPlGH.Problem.AssembleRoundRim
public import SymPlGH.Problem.Ordered.OrderedCutIncidences
public import SymPlGH.Problem.Swept.SweptCellNamedPorts
public import SymPlGH.Problem.Swept.SweptRegionTrimmedDrawing
public import SymPlGH.Problem.Body.BodyMeasuredPortRoster
public import SymPlGH.Problem.Body.BodyComponentInterval
public import PlanarHom.PlaneDrawingMap
public import PlanarHom.PlaneDrawingCircleCutToHalfPlane
public import SymPlGH.Problem.DisjointExactVertexDisks

/-!
# The separated old body at the original swept window

The augmentation is derived from the original old drawing and
actual (window). A clipped lead of the old body has the same edge
and endpoint after the collar separates its occurrence from the
other ends at the contact centre.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (W : Plane ≃ₜ Plane)
  (clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W))

local notation "window" => D.sweptWindowDrawing W clear
/-- The window vertices on the frontier of the window disk. -/
abbrev SweptWindowRimSite := {v : D.SweptWindowVertex W // D.point v.val ∈ frontier (homeomorphicClosedDisk W)}
/-- The round rim row of the window rim sites. -/
abbrev SweptWindowRimRow := RoundRimRow W (fun v : D.SweptWindowRimSite W => D.point v.val.val)

/-- The rim sites as window vertices. -/
def sweptWindowRimName : D.SweptWindowRimSite W ↪ D.SweptWindowVertex W :=
  ⟨Subtype.val,Subtype.val_injective⟩

local notation "name" => sweptWindowRimName D W

/-- The only contacts on the original window rim are the original
vertices already assigned to it. The open old curves remain inside. -/
theorem sweptWindow_rimIntersection : frontier (homeomorphicClosedDisk W) ∩ (window).support =
    range (fun v : D.SweptWindowRimSite W => D.point v.val.val) := by
  apply subset_antisymm
  · rintro x ⟨on,⟨v,rfl⟩ | curve⟩
    · exact ⟨⟨v,on⟩,rfl⟩
    obtain ⟨e,t,rfl⟩ := mem_iUnion.mp curve
    by_cases first : t = 0
    · have oldOn : (window).point ((D.sweptWindowGraph W clear).src e) ∈ frontier (homeomorphicClosedDisk W) :=
        (window).curve_zero e ▸ (first ▸ on)
      exact ⟨⟨_,oldOn⟩,((window).curve_zero e).symm.trans (congrArg ((window).curve e) first.symm)⟩
    by_cases last : t = 1
    · have oldOn : (window).point ((D.sweptWindowGraph W clear).dst e) ∈ frontier (homeomorphicClosedDisk W) :=
        (window).curve_one e ▸ (last ▸ on)
      exact ⟨⟨_,oldOn⟩,((window).curve_one e).symm.trans (congrArg ((window).curve e) last.symm)⟩
    · exact (clear e.val t (inside_of_ne_endpoints first last) on).elim
  · rintro _ ⟨v,rfl⟩
    exact ⟨v.prop,Or.inl (mem_range_self (f := (window).point) v.val)⟩

variable (row : D.SweptWindowRimRow W)

/-- The canonical augmented graph of the original swept window. -/
abbrev sweptWindowAugmentedGraph := row.assembledGraph name (D.sweptWindowGraph W clear)

local notation "AUG" => sweptWindowAugmentedGraph D W clear row

/-- The original occurrences used to traverse the physical rim. -/
abbrev sweptWindowRim := row.selectedRim name (D.sweptWindowGraph W clear)

local notation "rim" => SelectedSubgraph.edges (sweptWindowRim D W clear row)

/-- The canonical augmentation keeps the original vertices and curves. -/
abbrev sweptWindowAugmentedDrawing : PlaneDrawing AUG :=
  row.withNamedRim name (fun _ : Unit => (window)) (fun _ _ => rfl)
    (fun _ => D.sweptWindow_rimIntersection W clear) ()

local notation "full" => sweptWindowAugmentedDrawing D W clear row

end PlanarHom.MultiGraph.PlaneDrawing
