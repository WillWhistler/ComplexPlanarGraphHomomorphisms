module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFourTerminalSeries

/-!
# XZZ device terminal orientation

The printed recurrence contracts `x_G(newRight, seam)`. The generic
series law contracts `device(seam, newRight)`. This module physically
swaps a four-terminal device's left and right ports, then identifies
the resulting graph count with the printed order. No symmetry of the
device's four-by-four table is assumed.
-/

@[expose] public section

namespace SymPlGH.Bridge

noncomputable section

open PlanarHom
open PlanarHom.MultiGraph

/-- Exchange the two sides of the terminals. -/
def xzzFourSwapVertex {I : Type*} :
    (Bool × Fin 2) ⊕ I → (Bool × Fin 2) ⊕ I
  | .inl (side, port) => .inl (!side, port)
  | .inr vertex => .inr vertex

/-- The device with its two sides exchanged. -/
def xzzFourSwapDevice {I F : Type*}
    (device : XZZFourBlock I F) : XZZFourBlock I F where
  src := xzzFourSwapVertex ∘ device.src
  dst := xzzFourSwapVertex ∘ device.dst

/-- Colouring the swapped vertex swaps the left and right boundary colourings. -/
theorem xzzFourColor_swapVertex {I : Type*}
    (left right : XZZPairState) (internal : I → Bool)
    (vertex : (Bool × Fin 2) ⊕ I) :
    xzzFourColor left right internal (xzzFourSwapVertex vertex) =
      xzzFourColor right left internal vertex := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, port⟩
      cases side <;> rfl
  | inr vertex => rfl

/-- A colouring covers the swapped device exactly when the swapped colouring covers the device. -/
theorem xzzFourSwapDevice_cover_iff {I F : Type*}
    (device : XZZFourBlock I F) (left right : XZZPairState)
    (internal : I → Bool) :
    XzzFourCover (xzzFourSwapDevice device) left right internal ↔
      XzzFourCover device right left internal := by
  constructor <;> intro h edge
  · have he := h edge
    simpa only [XzzFourCover, XzzGraphCover, xzzFourSwapDevice,
      Function.comp_apply, xzzFourColor_swapVertex] using he
  · have he := h edge
    simpa only [XzzFourCover, XzzGraphCover, xzzFourSwapDevice,
      Function.comp_apply, xzzFourColor_swapVertex] using he

/-- The cover count of a swapped device is the cover count with the boundary states swapped. -/
theorem xzzFourSwapDevice_coverCount {I F : Type*}
    [Fintype I] (device : XZZFourBlock I F)
    (left right : XZZPairState) :
    xzzFourCoverCount (xzzFourSwapDevice device) left right =
      xzzFourCoverCount device right left := by
  classical
  unfold xzzFourCoverCount
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight
    (fun internal => xzzFourSwapDevice_cover_iff device left right internal)

/-- The boundary vector of the series composition of `first` with the swapped `device`, at `(left,
    right)`, is the sum over seam states of the two cover counts. -/
theorem xzzFourBoundaryVector_series_paperOrder {I J F H : Type*}
    [Fintype I] [Fintype J]
    (first : XZZFourBlock I F) (device : XZZFourBlock J H)
    (left right : XZZPairState) :
    xzzFourBoundaryVector
        (xzzFourSeries first (xzzFourSwapDevice device)) (left, right) =
      ∑ seam : XZZPairState,
        xzzFourCoverCount first left seam *
          xzzFourCoverCount device right seam := by
  rw [xzzFourBoundaryVector, xzzFourCoverCount_series]
  simp only [xzzFourSwapDevice_coverCount]

end

end SymPlGH.Bridge
