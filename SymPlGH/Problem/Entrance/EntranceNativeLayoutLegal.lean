module

public import SymPlGH.Problem.Entrance.EntranceNativePieces
public import SymPlGH.Problem.NativeSeam.NativeSeamRosterCurrent
public import SymPlGH.Problem.NativeSeam.NativeSeamDiskAssembly

/-!
# Certify the completed entrance layout at its literal seam addresses

Every vacuum rail is balanced by its two actual paid graphs.
The old rails use their given original shared-cut balance. The
native connector certificate supplies planarity for the same rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I₀ U : Type} [Fintype I₀] [DecidableEq I₀] [Nonempty I₀] {lc rc : I₀ ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e, NumberedRimCapMeasure (A.vertex (Sum.inr e)).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr e)))
  (width : E × Bool → ℕ)
  {state : E → EntranceState source one} (J : ∀ e, EntranceCompletion DL DR (state e))
  (arity : ∀ e, (state e).arity = width (e,true) + width (e,false))
  (old : ∀ v, NativeOrderedRailPiece R (EntranceSitePort G width (.inl v))
    (entranceRailShore A row width J arity ∘ entranceSeam G width (.inl v)))

local notation "N" => entranceNativeGraph A row width J arity old

end SymPlGH.TwoSorted.NativeSourceOneRoster
