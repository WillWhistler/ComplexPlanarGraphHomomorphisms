module

public import SymPlGH.Problem.NativeSeam.NativeSeamPiecePartition
public import SymPlGH.Problem.NativeSeam.NativeSeamRegionReplacementValue

/-!
# The exact tensor of a separated site partition
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open SymPlGH.TwoSorted.NativeSourceOneRoster PlanarHom MultiGraph Set
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {C Wire Y : Type} {Port : C → Type} {NewPort : Y → Type}
  [Fintype C] [Fintype Wire] [Fintype Y]
  (A : NativeSeamPlacement R Port Wire) (site : C)

abbrev region (site : C) : Finset C := {site}

variable (out : ∀ p : Port site, A.seam site p ∉ A.internalWires (region site : Set C))
  (names : (Σ c, NewPort c) ≃ Port site)
  (tiles : ∀ c : Y, NativeOrderedRailPiece R (NewPort c) (A.shore ∘ A.seam site ∘ fun p => names ⟨c,p⟩))
  (draws : ∀ c, PlaneDrawing (toPlanarHomGraph ((tiles c).gadget.input.graph.val.toGraph
    (Classical.choose (tiles c).gadget.input.graph.property))))
  (fits : ∀ c, (draws c).support ⊆ A.placement.region site)
  (separate : Pairwise fun c d => Disjoint (draws c).support (draws d).support)
  (sockets : ∀ c p, (draws c).point ((tiles c).ports p) =
    (A.placement.piece site).point (A.graph.ports site (names ⟨c,p⟩)))

end SymPlGH.TwoSorted.NativeSeamPlacement
