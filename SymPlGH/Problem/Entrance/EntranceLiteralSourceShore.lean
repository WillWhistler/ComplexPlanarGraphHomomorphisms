module

public import SymPlGH.Problem.Entrance.EntranceNativePieces

/-!
# Read the original source shore through the measured comparison

The comparison reverses both the source tensor interval and
the printed source cap lane. Reading by the original directed
physical lane therefore recovers its original shore.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e, NumberedRimCapMeasure (A.vertex (Sum.inr e)).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr e)))

section ArbitraryState

variable (width : E × Bool → ℕ) {state : E → EntranceState source one}
  (J : ∀ e, EntranceCompletion DL DR (state e)) (arity : ∀ e, (state e).arity = width (e,true)+width (e,false))

end ArbitraryState

variable {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind)
  (chooseEnd : E → Bool → Slot) (same : ∀ e, kind (chooseEnd e false) = kind (chooseEnd e true))

/-- The two widths are those of the actual retained comparison
encodings, before reversing either physical cap. -/
def entranceComparisonEncodingWidths : E × Bool → ℕ
  | (e,false) => (roster.encoding (chooseEnd e false)).arity
  | (e,true) => (roster.comparison (chooseEnd e false) (chooseEnd e true) (same e)).1.arity

private abbrev bout (e : E) := roster.comparisonState (chooseEnd e false) (chooseEnd e true) (same e)
abbrev EntranceLiteralSourceShore.width := entranceComparisonEncodingWidths roster chooseEnd same
open EntranceLiteralSourceShore

end SymPlGH.TwoSorted.NativeSourceOneRoster
