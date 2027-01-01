module

public import SymPlGH.Problem.DetachedSeamCapIntervals
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredFactorEnds

/-!
# Retain the paired connector bands of a placed host product
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph SymPlGH.OrderedPortDrawing Set unitInterval

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W T Z U V : Type} {Port : S → Type} {Other : T → Type} {Third : U → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z}
  {C : NativeSeamPlacement R Third V} {selected : Set S} {next : Set T}

namespace RetainedFactors

/-- The same named tile keeps its whole measured region. -/
def ReadsRegions (keep : RetainedFactors A B selected) : Prop :=
  ∀ s, B.placement.region (keep.site s) = A.placement.region s.val

end RetainedFactors

namespace RegionReplacement

variable {Y E : Type} {NewPort : Y → Type} {site : S}

end RegionReplacement

/-- The original band of the four directed product joints. Each
paired cap bounds the corresponding child region, which may now
contain several exposed tiles. -/
structure MeasuredHostProductBand (A : NativeSeamPlacement R Port W) (left right : Set S)
    (product : S) (joint : Fin 4 → W × Bool) where
  room : Plane ≃ₜ Plane
  serialRooms : Bool → Plane ≃ₜ Plane
  childRooms : Bool → Plane ≃ₜ Plane
  links : Fin 4 → C(I,Plane)
  band : DetachedSeamBand room serialRooms links
  caps : DetachedSeamPairedCaps band childRooms
  serialFits : ∀ s, homeomorphicClosedDisk (serialRooms s) ⊆ homeomorphicClosedDisk room
  childFits : ∀ s, homeomorphicClosedDisk (childRooms s) ⊆ homeomorphicClosedDisk (serialRooms false)
  productRegion : A.placement.region product = homeomorphicClosedDisk (serialRooms true)
  leftWithin : ∀ c ∈ left, A.placement.region c ⊆ homeomorphicClosedDisk (childRooms false)
  rightWithin : ∀ c ∈ right, A.placement.region c ⊆ homeomorphicClosedDisk (childRooms true)
  curve : ∀ j, A.placement.connector (joint j).1 = links j
  enters : ∀ j, (joint j).2 = true

namespace MeasuredHostProductBand

variable {left right : Set S} {product : S} {joint : Fin 4 → W × Bool}
  (read : MeasuredHostProductBand A left right product joint)

/-- Transport the named band without changing its geometry. -/
def transport {newProduct : T} {newLeft newRight : Set T} {newJoint : Fin 4 → Z × Bool}
    (productRegion : B.placement.region newProduct = A.placement.region product)
    (insideLeft : ∀ c ∈ newLeft, B.placement.region c ⊆ homeomorphicClosedDisk (read.childRooms false))
    (insideRight : ∀ c ∈ newRight, B.placement.region c ⊆ homeomorphicClosedDisk (read.childRooms true))
    (curves : ∀ j, B.placement.connector (newJoint j).1 = A.placement.connector (joint j).1)
    (directions : ∀ j, (newJoint j).2 = (joint j).2) :
    MeasuredHostProductBand B newLeft newRight newProduct newJoint where
  room := read.room
  serialRooms := read.serialRooms
  childRooms := read.childRooms
  links := read.links
  band := read.band
  caps := read.caps
  serialFits := read.serialFits
  childFits := read.childFits
  productRegion := productRegion.trans read.productRegion
  leftWithin := insideLeft
  rightWithin := insideRight
  curve j := (curves j).trans (read.curve j)
  enters j := (directions j).trans (read.enters j)

/-- Refining either child keeps the old product and all four rails. -/
def retain (keep : RetainedFactors A B selected) (regions : keep.ReadsRegions)
    (outside : product ∉ selected) {newLeft newRight : Set T}
    (insideLeft : ∀ c ∈ newLeft, B.placement.region c ⊆ homeomorphicClosedDisk (read.childRooms false))
    (insideRight : ∀ c ∈ newRight, B.placement.region c ⊆ homeomorphicClosedDisk (read.childRooms true)) :
    MeasuredHostProductBand B newLeft newRight (keep.site ⟨product,outside⟩) (keep.endName ∘ joint) :=
  read.transport (regions ⟨product,outside⟩) insideLeft insideRight
    (fun j => keep.curve (joint j).1) (fun _ => rfl)

end MeasuredHostProductBand
end SymPlGH.TwoSorted.NativeSeamPlacement
