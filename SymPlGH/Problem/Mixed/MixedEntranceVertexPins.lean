module

public import SymPlGH.Problem.Mixed.MixedEntranceOriginalScalar
public import SymPlGH.Problem.Mixed.MixedEntranceSourceWord

/-!
# Read the literal original directed sockets of a mixed vertex table

Every retained port belongs to a particular original half-ribbon.
The indexed colour comes from that occurrence in the given signed
word or singleton host assignment.
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {V E H : Type} {G : MultiGraph V (E ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e : E, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind) {count : ℕ}
  (coupons : Fin count → FixedCoupon original kind)
  (first last : E → Slot) (same : ∀ e, kind (first e) = kind (last e))

abbrev localWidths := mixedSignedComparisonWidths roster first last same
abbrev MixedEntranceVertexPins.siteChoice (e : E) : EntranceLabel count kind := .inr ⟨(first e,last e),same e⟩
open MixedEntranceVertexPins
abbrev localState (e : E) := roster.entranceCompletion coupons (siteChoice first last same e)
abbrev localShape (e : E) : (roster.entranceState coupons (siteChoice first last same e)).arity =
    localWidths roster first last same (e,true)+localWidths roster first last same (e,false) := rfl

local notation "W" => localWidths roster first last same
local notation "J" => localState roster coupons first last same
local notation "sizes" => localShape roster coupons first last same
local notation "Colour" => Fin l ⊕ Fin r
local notation "Y[" e
    "]" => EntranceWithHosts (fun n => Fin (roster.encoding (first n)).arity → Colour) (Fin 1 → Colour) e
local notation "Z[" e "]" => EntranceWithHosts (fun n => Fin (roster.comparison (first n) (last n) (same n)).1.arity → Colour) (Fin 1 → Colour) e

variable (old : ∀ v, NativeOrderedRailPiece R (MixedEntrancePort G (localWidths roster first last same) (.inl v))
    (mixedEntranceRailShore A row (localWidths roster first last same) (localState roster coupons first last same)
      (localShape roster coupons first last same) ∘ mixedEntranceSeam G (localWidths roster first last same) (.inl v)))

end SymPlGH.TwoSorted.NativeSourceOneRoster
