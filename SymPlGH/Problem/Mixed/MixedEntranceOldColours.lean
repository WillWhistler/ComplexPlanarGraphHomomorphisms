module

public import SymPlGH.Problem.Mixed.MixedEntrancePieceReads

/-!
# Original signed fine words and one left colour per physical host

The typed old assignment records the original signed lane conditions.
A direct physical host receives one finite left colour, shared at its
two retained endpoint names.
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open scoped Classical

private def readLeft {l r : ℕ} (col : Fin l ⊕ Fin r) (side : shoreSide col = false) : Fin l :=
  match col with
  | .inl i => i
  | .inr _ => (Bool.false_ne_true side.symm).elim

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {V E H : Type} {G : MultiGraph V (E ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e : E, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  (width : E × Bool → ℕ)
  {state : E → EntranceState source one} (J : ∀ e, EntranceCompletion DL DR (state e))
  (arity : ∀ e, (state e).arity = width (e,true)+width (e,false))
  (old : ∀ v, NativeOrderedRailPiece R (MixedEntrancePort G width (.inl v))
    (mixedEntranceRailShore A row width J arity ∘ mixedEntranceSeam G width (.inl v)))

local notation "N" => mixedEntranceGraph A row width J arity old
local notation "names" => (mixedEntranceBaseAndBank width).symm
local notation "Colour" => Fin l ⊕ Fin r

end SymPlGH.TwoSorted.NativeSourceOneRoster
