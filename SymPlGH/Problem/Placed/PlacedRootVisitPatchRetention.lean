module

public import SymPlGH.Problem.Native.NativeCopyPatchRetention
public import SymPlGH.Problem.Native.NativeRootArmInlet
public import SymPlGH.Problem.Placed.PlacedRootVisitDirectory

/-!
# Keep the printed root visits of untouched measured COPYs
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record

open SymPlGH.TwoSorted NativeSeamPlacement
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {S W T Z : Type} {Port : S → Type} {Other : T → Type}
  {A : NativeSeamPlacement R Port W} {B : NativeSeamPlacement R Other Z} {edited : Set S}
  [Finite W]

namespace PlacedRootVisitRow

variable {visits : List PhysicalRootPort} (row : PlacedRootVisitRow A visits)

section Relabel

variable (name : PhysicalRootPort → PhysicalRootPort)

end Relabel

section Transport

variable [Finite Z] (keep : RetainedMeasuredFactors A B edited)
  (off : ∀ c ∈ row.boundary.inventory.region, c ∉ edited) (law : keep.ReadsCopyTransport)

/-- Keep every printed visit on the same physical COPY with its
transported directed end. -/
def transport : PlacedRootVisitRow B visits := by
  let boundary := row.boundary.transport keep off law
  have packed := MeasuredCopyInventory.PackedNeutralOrderedContour.transport
    row.boundary.inventory keep off law row.packed
  rw [List.map_ofFn] at packed
  exact ⟨row.side,row.arms,boundary,row.rank,row.positive,packed⟩

end Transport

section Replacement

variable {Y E : Type} {NewPort : Y → Type} [Finite E] {clip : Option (A.ExteriorClip edited)}
  (patch : A.RegionReplacement edited NewPort E clip)
  (off : ∀ c ∈ row.boundary.inventory.region, c ∉ edited)

/-- The retained wire at an occupied root visit, including visits whose
other endpoint is reattached by the patch. -/
def exteriorWire (j : Fin visits.length) : A.ExteriorWire edited :=
  ⟨(row.name j).1,fun dead => off _ (row.owns j) (dead (row.name j).2)⟩

private def fallback : A.ExteriorWire edited ⊕ E :=
  .inl (row.exteriorWire off (row.rank.symm none))

end Replacement

end PlacedRootVisitRow

namespace PlacedRootVisitDirectory

variable {roots : RootRoster} {black : List ℕ} {next : RootRoster} {nextBlack : List ℕ}
  (directory : PlacedRootVisitDirectory A roots black)

/-- A surviving row is read at its retained place in the printed root
roster. Its COPY sites remain outside the selected region. -/
structure RetainedRow (edited : Set S) (i : Fin next.length) where
  before : Fin roots.length
  visits : physicalVisitsAtRoot roots black before = physicalVisitsAtRoot next nextBlack i
  live : ∀ c ∈ (directory.row before).boundary.inventory.region, c ∉ edited

section Transport

variable [Finite Z] (keep : RetainedMeasuredFactors A B edited) (law : keep.ReadsCopyTransport)

end Transport

variable {Y E : Type} {NewPort : Y → Type} [Finite E] {clip : Option (A.ExteriorClip edited)}
  (patch : A.RegionReplacement edited NewPort E clip)

end PlacedRootVisitDirectory
end SymPlGH.Record
