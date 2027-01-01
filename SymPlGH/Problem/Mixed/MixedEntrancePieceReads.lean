module

public import SymPlGH.Problem.Entrance.EntranceNamedRailColours
public import SymPlGH.Problem.Mixed.MixedEntrancePieces
public import SymPlGH.Problem.Mixed.MixedEntranceRailNumbers
public import SymPlGH.Problem.Entrance.EntranceNamedContour
public import SymPlGH.Problem.Entrance.EntranceFiredComparisonContraction

/-!
# Read the literal mixed pieces on the same original rails

The old vertex and the signed owner use the exact shared colours in
both of their original named contour directions. Only the signed
owner's four additional axes refer to the paid bank colours.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeOrderedRailPiece
open scoped Classical BigOperators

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
local notation "Pieces" => mixedEntrancePieces A row width J arity old
local notation "names" => (mixedEntranceBaseAndBank width).symm
local notation "Colour" => Fin l ⊕ Fin r
local notation "Sea" => mixedEntranceSeam G width

theorem MixedEntrancePieceReads.bankSide (e : E) (b : Bool) (i : Fin 2) : (N).side (names (.inr (e,b,i))) = b := rfl
open MixedEntrancePieceReads

/-- The same finite split of typed shared colours, with the
physical host counted as one old rail coordinate. -/
abbrev mixedEntranceAssignmentChart := entranceNamedSharedColourChart (N) (names) (bankSide A row width J arity old)

/-- Recover the old shared name from an original fine half-lane. -/
def mixedEntranceOldName : EntranceFineLane (mixedEntranceWidth (H := H) width) → EntranceFineLane width ⊕ H
  | ⟨(.inl e,b),i⟩ => .inl ⟨(e,b),i⟩
  | ⟨(.inr h,_),_⟩ => .inr h

private theorem oldName_at (a : EntranceFineLane (mixedEntranceWidth (H := H) width)) :
    mixedEntranceOldRail width a = (names) (.inl (mixedEntranceOldName width a)) := by
  rcases a with ⟨⟨(e|h),b⟩,i⟩ <;> rfl

/-- The original measured signed output slot at the mixed midpoint. -/
def mixedEntranceOutputLane (e : E) (i : Fin (state e).arity) : EntranceFineLane (mixedEntranceWidth (H := H) width) :=
  entranceComparisonOutputLane A (Sum.inl e) (row e) (mixedEntranceWidth width) (arity e) i

variable (a : EntranceNamedOldAssignment (mixedEntranceGraph A row width J arity old)
    (mixedEntranceBaseAndBank width).symm)
  (b : EntranceBankAssignment (l := l) (r := r) (E := E))

local notation "oldColour" => entranceNamedOldColour (N) (names) a
private abbrev resource := (mixedEntranceAssignmentChart A row width J arity old).symm (a,b)
local notation "pins" => (N).sharedColour (resource A row width J arity old a b)

private theorem old_pins (p : EntranceFineLane (mixedEntranceWidth (H := H) width)) :
    pins (mixedEntranceOldRail width p) = oldColour (mixedEntranceOldName width p) := by
  rw [oldName_at]
  exact entranceNamedSharedColour_old (N) (names) (bankSide A row width J arity old) a b _

end SymPlGH.TwoSorted.NativeSourceOneRoster
