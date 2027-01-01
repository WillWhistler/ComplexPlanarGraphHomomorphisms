module

public import SymPlGH.Problem.NativeSeam.NativeSeamWholeTileCut
public import SymPlGH.Problem.NativeSeam.NativeSeamCutContraction
public import SymPlGH.Core.LabelledCycleMatrixProduct
public import SymPlGH.Problem.Native.NativeRetainedHostPaths

/-!
# Contract a connected region of paid COPY tiles
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open SymPlGH.Record SymPlGH.TwoSorted.NativeSourceOneRoster Set
open scoped Classical BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {C Wire : Type} {Port : C → Type} [Fintype C] [Fintype Wire]
  {A : NativeSeamPlacement R Port Wire} {region : Finset C}

local notation "inside" => A.internalWires (region : Set C)
local notation "Socket" => A.CutSocket (region : Set C)

variable (anchor : A.CutSocket (region : Set C)) (side : Bool) (scale : C → P.field.Kˣ)

/-- The original COPY region has one marked exterior control.
All tile ports lead to it along the same named seams of the cut. -/
structure PaidCopyRegion : Prop where
  grade : ∀ c ∈ region, ∀ p : Port c, A.shore (A.seam c p) = side
  delta : ∀ c ∈ region, ∀ colour : Port c → Fin q,
    (A.pieces c).socketTensor (cyclicShoreColour side ∘ colour) =
      if ∀ p r, colour p = colour r then (scale c : P.field.K) else 0
  connected : ∀ c ∈ region, ∀ p : Port c,
    ∃ path : A.HostSocketLink (A.ends ⟨c,p⟩) (anchor.val.1.val,anchor.val.2),
      path.UsesTilesOutside ((region : Set C)ᶜ)

namespace PaidCopyRegion

variable {anchor side scale} (copy : PaidCopyRegion anchor side scale)

end PaidCopyRegion
end SymPlGH.TwoSorted.NativeSeamPlacement
