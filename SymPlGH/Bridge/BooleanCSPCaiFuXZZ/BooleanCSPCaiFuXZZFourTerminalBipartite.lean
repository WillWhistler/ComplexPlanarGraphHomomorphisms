module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFourTerminalDegree

/-!
# Bipartitions of XZZ four-terminal chains

The literal series graph preserves a two-colouring when the colours of
its identified terminal pairs agree. This isolates the exact local
colour information a concrete XZZ device must supply. The explicit
Fig. 3 instance is in `BooleanCSPCaiFuXZZFig3Device`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph

/-- A proper two-colouring of a four-terminal block. -/
structure XZZFourBipartition {I F : Type*}
    (block : XZZFourBlock I F) where
  side : (Bool × Fin 2) ⊕ I → Bool
  proper : ∀ edge : F, side (block.src edge) ≠ side (block.dst edge)

/-- The sides of the series composition from the sides of its two parts. -/
def xzzFourSeriesSide {I J : Type*}
    (firstSide : (Bool × Fin 2) ⊕ I → Bool)
    (secondSide : (Bool × Fin 2) ⊕ J → Bool) :
    (Bool × Fin 2) ⊕ XZZSeriesInternal I J → Bool
  | .inl (false, port) => firstSide (.inl (false, port))
  | .inl (true, port) => secondSide (.inl (true, port))
  | .inr (.inl port) => firstSide (.inl (true, port))
  | .inr (.inr (.inl index)) => firstSide (.inr index)
  | .inr (.inr (.inr index)) => secondSide (.inr index)

/-- The series side colouring agrees with the first side colouring on the left block. -/
theorem xzzFourSeriesSide_leftEmbed {I J : Type*}
    (firstSide : (Bool × Fin 2) ⊕ I → Bool)
    (secondSide : (Bool × Fin 2) ⊕ J → Bool)
    (vertex : (Bool × Fin 2) ⊕ I) :
    xzzFourSeriesSide firstSide secondSide (xzzFourLeftEmbed vertex) =
      firstSide vertex := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, port⟩
      cases side <;> rfl
  | inr index => rfl

/-- The series side colouring agrees with the second side colouring on the right block. -/
theorem xzzFourSeriesSide_rightEmbed {I J : Type*}
    (firstSide : (Bool × Fin 2) ⊕ I → Bool)
    (secondSide : (Bool × Fin 2) ⊕ J → Bool)
    (hmatch : ∀ port : Fin 2,
      firstSide (.inl (true, port)) =
        secondSide (.inl (false, port)))
    (vertex : (Bool × Fin 2) ⊕ J) :
    xzzFourSeriesSide firstSide secondSide (xzzFourRightEmbed vertex) =
      secondSide vertex := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, port⟩
      cases side with
      | false => exact hmatch port
      | true => rfl
  | inr index => rfl

/-- Literal bipartition transport across a two-terminal-pair seam. -/
def XZZFourBipartition.series {I J F H : Type*}
    {first : XZZFourBlock I F} {second : XZZFourBlock J H}
    (firstColor : XZZFourBipartition first)
    (secondColor : XZZFourBipartition second)
    (hmatch : ∀ port : Fin 2,
      firstColor.side (.inl (true, port)) =
        secondColor.side (.inl (false, port))) :
    XZZFourBipartition (xzzFourSeries first second) where
  side := xzzFourSeriesSide firstColor.side secondColor.side
  proper := by
    intro edge
    cases edge with
    | inl edge =>
        simpa only [xzzFourSeries, xzzFourSeriesSide_leftEmbed] using
          firstColor.proper edge
    | inr edge =>
        simpa only [xzzFourSeries,
          xzzFourSeriesSide_rightEmbed _ _ hmatch] using
          secondColor.proper edge

/-- The initial edge uses the existing vertex colours. -/
def XZZFourBipartition.anchored {I F : Type*}
    {device : XZZFourBlock I F}
    (color : XZZFourBipartition device)
    (hleft : color.side (.inl (false, 0)) ≠
      color.side (.inl (false, 1))) :
    XZZFourBipartition (xzzFourAnchoredDevice device) where
  side := color.side
  proper := by
    intro edge
    cases edge with
    | inl _ => exact hleft
    | inr edge => exact color.proper edge

/-- A uniform terminal colouring is sufficient for indefinitely
repeating the same four-terminal device. The colours of its two
terminal pairs need not be fixed to a particular orientation. -/
structure XZZFourUniformBipartition {I F : Type*}
    (block : XZZFourBlock I F) (boundarySide : Fin 2 → Bool) extends
    XZZFourBipartition block where
  boundary : ∀ side port,
    toXZZFourBipartition.side (.inl (side, port)) = boundarySide port

/-- The uniform bipartition of the anchored device. -/
def XZZFourUniformBipartition.anchored {I F : Type*}
    {device : XZZFourBlock I F} {boundarySide : Fin 2 → Bool}
    (color : XZZFourUniformBipartition device boundarySide)
    (hopposite : boundarySide 0 ≠ boundarySide 1) :
    XZZFourUniformBipartition
      (xzzFourAnchoredDevice device) boundarySide where
  toXZZFourBipartition := color.toXZZFourBipartition.anchored (by
    rw [color.boundary false 0, color.boundary false 1]
    exact hopposite)
  boundary := color.boundary

/-- The uniform bipartition of a series composition. -/
def XZZFourUniformBipartition.series {I J F H : Type*}
    {first : XZZFourBlock I F} {device : XZZFourBlock J H}
    {boundarySide : Fin 2 → Bool}
    (firstColor : XZZFourUniformBipartition first boundarySide)
    (deviceColor : XZZFourUniformBipartition device boundarySide) :
    XZZFourUniformBipartition
      (xzzFourSeries first device) boundarySide where
  toXZZFourBipartition :=
    firstColor.toXZZFourBipartition.series
      deviceColor.toXZZFourBipartition (by
        intro port
        rw [firstColor.boundary true port,
          deviceColor.boundary false port])
  boundary := by
    intro side port
    cases side with
    | false => exact firstColor.boundary false port
    | true => exact deviceColor.boundary true port

/-- The uniform bipartition of the iterated anchored device. -/
def XZZFourUniformBipartition.iteratedAnchored
    {I F : Type*} {device : XZZFourBlock I F}
    {boundarySide : Fin 2 → Bool}
    (color : XZZFourUniformBipartition device boundarySide)
    (hopposite : boundarySide 0 ≠ boundarySide 1) :
    (n : ℕ) →
      XZZFourUniformBipartition
        (xzzFourIteratedGraph (xzzFourAnchoredDevice device) device n)
        boundarySide
  | 0 => color.anchored hopposite
  | n + 1 => (color.iteratedAnchored hopposite n).series color

/-- Reversing the device's physical terminal pairs preserves the same
uniform boundary colouring. This is the orientation used by the paper's
transfer matrix. -/
def XZZFourUniformBipartition.swapped {I F : Type*}
    {device : XZZFourBlock I F} {boundarySide : Fin 2 → Bool}
    (color : XZZFourUniformBipartition device boundarySide) :
    XZZFourUniformBipartition
      (xzzFourSwapDevice device) boundarySide where
  toXZZFourBipartition :=
    { side := fun vertex => color.side (xzzFourSwapVertex vertex)
      proper := by
        intro edge
        change color.side (xzzFourSwapVertex
            (xzzFourSwapVertex (device.src edge))) ≠
          color.side (xzzFourSwapVertex
            (xzzFourSwapVertex (device.dst edge)))
        rw [xzzFourSwapVertex_involutive,
          xzzFourSwapVertex_involutive]
        exact color.proper edge }
  boundary := by
    intro side port
    simpa [xzzFourSwapVertex] using color.boundary (!side) port

end SymPlGH.Bridge
