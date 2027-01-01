module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFourTerminalCapDegree

/-!
# Two-colouring of the literal XZZ cap

Each hub has the opposite colour from its two same-track corners.
Its degree-one external terminal then has the corner colour. The two
external terminals are on opposite shores, as required for replacing
a bipartite host edge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph

/-- A proper two-colouring of a two-terminal block. -/
structure XZZTwoTerminalBipartition {I F : Type*}
    (block : MultiGraph (Bool ⊕ I) F) where
  side : Bool ⊕ I → Bool
  proper : ∀ edge : F, side (block.src edge) ≠ side (block.dst edge)

/-- The sides of the cap from a uniform bipartition of its block. -/
def xzzFourCapSide {I F : Type*}
    {block : XZZFourBlock I F} {boundarySide : Fin 2 → Bool}
    (color : XZZFourUniformBipartition block boundarySide) :
    Bool ⊕ XZZCapInternal I → Bool
  | .inl false => boundarySide 0
  | .inl true => boundarySide 1
  | .inr (.inl old) => color.side old
  | .inr (.inr false) => !boundarySide 0
  | .inr (.inr true) => !boundarySide 1

/-- The bipartition of the cap of a block with a uniform bipartition. -/
def XZZFourUniformBipartition.cap {I F : Type*}
    {block : XZZFourBlock I F} {boundarySide : Fin 2 → Bool}
    (color : XZZFourUniformBipartition block boundarySide) :
    XZZTwoTerminalBipartition (xzzFourCap block) where
  side := xzzFourCapSide color
  proper := by
    intro edge
    rcases edge with (edge | pair | side)
    · simpa only [xzzFourCap, xzzFourCapSide] using color.proper edge
    · rcases pair with ⟨side, port⟩
      cases side <;> fin_cases port <;>
        simp [xzzFourCap, xzzFourCapSide, color.boundary]
    · cases side <;>
        simp [xzzFourCap, xzzFourCapSide]

/-- The uniform bipartition of the iterated Fig. 3 part. -/
def xzzFig3PartUniform (n : ℕ) :
    XZZFourUniformBipartition
      (xzzFourIteratedGraph
        (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
        (xzzFourSwapDevice xzzFig3Device) n)
      (fun port => port = 0) :=
  (xzzFig3DeviceBipartition.swapped).iteratedAnchored (by decide) n

/-- The bipartition of the capped Fig. 3 part. -/
def xzzFig3CappedPartBipartition (n : ℕ) :
    XZZTwoTerminalBipartition
      (xzzFourCap
        (xzzFourIteratedGraph
          (xzzFourAnchoredDevice (xzzFourSwapDevice xzzFig3Device))
          (xzzFourSwapDevice xzzFig3Device) n)) :=
  (xzzFig3PartUniform n).cap

/-- The two terminals of the capped part lie on opposite sides of the bipartition. -/
theorem xzzFig3CappedPart_terminal_opposite (n : ℕ) :
    (xzzFig3CappedPartBipartition n).side (.inl false) ≠
      (xzzFig3CappedPartBipartition n).side (.inl true) := by
  simp [xzzFig3CappedPartBipartition,
    XZZFourUniformBipartition.cap, xzzFourCapSide]

end SymPlGH.Bridge
