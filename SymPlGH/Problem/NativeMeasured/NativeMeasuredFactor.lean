module

public import SymPlGH.Problem.NativeSeam.NativeSeamParallelRefinement

/-!
# Read a paid factor on the placed graph
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement

open PlanarHom MultiGraph Set unitInterval
open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeOrderedRailPiece
open SymPlGH.Record.CheckerboardSiteCoupon (localSocket_injective)
open scoped Classical

variable {q n m : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {word : Fin n → Bool} {other : Fin m → Bool}
  {Site Wire : Type} {Port : Site → Type}

abbrev NativeMeasuredFactor.selection (site : Site) : Finset Site := {site}
open NativeMeasuredFactor

/-- The original numbered factor on an actual tile, with the
order of its measured contour and the same named outside wires. -/
structure MeasuredFactor (A : NativeSeamPlacement R Port Wire) (site : Site)
    (G : ResidueBoundaryGadget R word) where
  rank : Fin n ≃ Fin (A.pieces site).width
  input : (A.pieces site).gadget.input = G.input
  ports : ∀ i, localSocketNumber ((A.pieces site).gadget.ports (rank i)) = localSocketNumber (G.ports i)
  outside : ∀ p : Port site, A.seam site p ∉ A.internalWires (selection site : Set Site)
  room : Plane ≃ₜ Plane
  base : Circle
  time : Fin n → I
  fits : homeomorphicClosedDisk room ⊆ A.placement.region site
  live : ∀ i, Inside (time i)
  sorted : StrictMono time
  point : ∀ i, roundRimTraversal room base (time i) =
    (A.placement.piece site).point (A.graph.ports site ((A.pieces site).order (rank i)))

namespace MeasuredFactor

variable {A : NativeSeamPlacement R Port Wire} {site : Site}
  {G : ResidueBoundaryGadget R word} (F : A.MeasuredFactor site G)

/-- The original factor's port order as named sockets of the tile. -/
def order : Fin n ≃ Port site := F.rank.trans (A.pieces site).order

/-- The word of a measured factor is the shore of its ordered seam ports. -/
theorem typed : word = A.shore ∘ A.seam site ∘ F.order := by
  funext i
  have side (W : GraphCode) (p : ShoreVertices W) : (localSocketNumber p).1 = shoreSide p := by
    cases p <;> rfl
  have printed := congrArg Prod.fst (F.ports i)
  rw [side,side,(A.pieces site).gadget.typed,G.typed] at printed
  exact printed.symm

/-- The socket tensor of the piece at a site of a measured factor is the gadget tensor at the pins
    read in the factor's port order. -/
theorem tensor (pins : Port site → Fin q ⊕ Fin q) :
    (A.pieces site).socketTensor pins = G.tensor (pins ∘ F.order) := by
  have read (i : Fin (A.pieces site).width) :
      localSocketNumber ((A.pieces site).gadget.ports i) =
        localSocketNumber (G.ports (F.rank.symm i)) := by
    simpa only [Equiv.apply_symm_apply] using F.ports (F.rank.symm i)
  have pinsRead : (pins ∘ F.order) ∘ F.rank.symm = pins ∘ (A.pieces site).order := by
    funext i
    simp only [Function.comp_apply,order,Equiv.trans_apply,Equiv.apply_symm_apply]
  rw [socketTensor,← pinsRead]
  exact (A.pieces site).gadget.tensor_reorderedNumberedPorts G F.rank.symm F.input read _

end MeasuredFactor
end SymPlGH.TwoSorted.NativeSeamPlacement
