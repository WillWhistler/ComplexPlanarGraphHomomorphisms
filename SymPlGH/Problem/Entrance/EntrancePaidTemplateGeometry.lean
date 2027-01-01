module

public import SymPlGH.Problem.Entrance.EntranceNativePieces
public import SymPlGH.Problem.Entrance.EntrancePaidTemplateRows

/-!
# Read the emitted templates in the actual native contours

The numerical rows use the original comparison banks, the measured
outgoing lane permutation, and the two actual marked source graphs.
Choosing the physical order as the logical order fixes the printed
position word to the identity at each coupon.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOrderedRailPiece

open SymPlGH.TwoSorted.NativeRailPiece

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Socket : Type} {side : Socket → Bool}

/-- Using the physical order as the logical order prints exactly
the physical positions and the addresses at those positions. -/
theorem templateOccurrence_physicalOrder (C : NativeOrderedRailPiece R Socket side) (names : Socket → TemplateSocket) :
    C.templateOccurrence C.order names =
      (C.gadget.input, List.ofFn (localSocketNumber ∘ C.gadget.ports), List.range C.width,
          List.ofFn (names ∘ C.order)) := by
  have positions : (fun i : Fin C.width => ((C.order.trans C.order.symm) i).val) = Fin.val := by
    funext i
    exact congrArg Fin.val (C.order.symm_apply_apply i)
  change (_,_,List.ofFn (fun i : Fin C.width => ((C.order.trans C.order.symm) i).val),_) = _
  have indices : List.ofFn (Fin.val : Fin C.width → ℕ) = List.range C.width :=
    List.ofFn_eq_map.trans List.map_coe_finRange_eq_range
  rw [positions,indices]

/-- The named piece's literal physical template does not change the
original marked graph or its port vertices. -/
theorem nameSockets_templateOccurrence_physicalOrder {n : ℕ} {word : Fin n → Bool}
    (C : ResidueBoundaryGadget R word) (order : Fin n ≃ Socket) (typed : word = side ∘ order)
    (names : Socket → TemplateSocket) :
    (nameSockets C order typed).templateOccurrence order names =
      (C.input,List.ofFn (localSocketNumber ∘ C.ports),List.range n,List.ofFn (names ∘ order)) := by
  cases typed
  exact templateOccurrence_physicalOrder _ names

end SymPlGH.TwoSorted.NativeOrderedRailPiece

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeOrderedRailPiece
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e, NumberedRimCapMeasure (A.vertex (Sum.inr e)).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr e)))
  (width : E × Bool → ℕ)
  {state : E → EntranceState source one} (J : ∀ e, EntranceCompletion DL DR (state e))
  (arity : ∀ e, (state e).arity = width (e,true) + width (e,false))

/-- The old shared name in a completed output position retains the
literal measured comparison contour, including both reverse bits. -/
def entranceComparisonOldSocket {n : ℕ}
    (wire : EntranceSharedRail width → TemplateSocket) (e : E) (arity : n = width (e,true)+width (e,false))
    (i : Fin n) : TemplateSocket :=
  wire (entranceSeam G width (.inr (.inl e)) ((comparisonPortNumber A.strip e (row e) width arity).symm
      (Fin.natAdd 4 i)))

variable (old : ∀ v, NativeOrderedRailPiece R (EntranceSitePort G width (.inl v))
    (entranceRailShore A row width J arity ∘ entranceSeam G width (.inl v)))

end SymPlGH.TwoSorted.NativeSourceOneRoster
