module

public import SymPlGH.Problem.Mixed.MixedEntrancePieces

/-!
# Read the original source words of both kinds of rail

The signed width and chart come from its literal source-one comparison.
The direct host has one left lane, the original left inclusion and gauge
one at both ends.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {V E H : Type} {G : MultiGraph V (E ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e : E, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot] {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind)
  (first last : E → Slot) (same : ∀ e, kind (first e) = kind (last e))

local notation "before[" e "]" => roster.encoding (first e)
local notation "after[" e "]" => (roster.comparison (first e) (last e) (same e)).1
local notation "Raw[" e "]" => NativeOriginalSegment.Index (original (kind (first e)))

/-- The actual two encoded widths of a signed old ribbon. Both
physical host halves use `mixedEntranceWidth`'s singleton case. -/
abbrev mixedSignedComparisonWidths (a : E × Bool) : ℕ :=
  if a.2 then (after[a.1]).arity else (before[a.1]).arity

local notation "W" => mixedSignedComparisonWidths roster first last same
local notation "state" => fun e => roster.comparisonState (first e) (last e) (same e)

abbrev MixedEntranceSourceWord.sourceArity (e : E) : ((state) e).arity = W (e,true)+W (e,false) := rfl
open MixedEntranceSourceWord

variable (J : ∀ e, EntranceCompletion DL DR (roster.comparisonState (first e) (last e) (same e)))

/-- A signed source reads the actual source-one word on its
original half-lane. Both the bent input and its cap are reversed. -/
theorem mixedEntranceRailShore_signedSource (e : E)
    (orientation : (row e).reverseCap = (A.row (.inr (.inl e))).reverseCap)
    (i : Fin (before[e]).arity) :
    mixedEntranceRailShore A row W J (sourceArity roster first last same) (.inl (.inl ⟨(e,false),i⟩)) =
      (before[e]).word i := by
  let coordinate := comparisonPortNumber A.strip (.inl e) (row e) (mixedEntranceWidth W)
    (sourceArity roster first last same e)
  have back : (row e).reverseCap (comparisonArm G (.inl e) false) = true := by
    rw [orientation,A.reverseCap_of_dart]
    rfl
  change shoreSide ((J e).owner.placed.gadget.ports (coordinate (.inr ⟨false,i⟩))) = _
  have lane := comparisonPortNumber_oldLast A.strip (.inl e) (row e) (mixedEntranceWidth W)
    (sourceArity roster first last same e) i
  change coordinate (.inr ⟨false,i⟩) = _ at lane
  rw [(J e).owner.placed.gadget.typed,lane,back,operatorContour,Fin.append_right]
  change (Fin.append (after[e]).word ((before[e]).word ∘ Fin.rev)) (Fin.natAdd (after[e]).arity i.rev) = _
  rw [Fin.append_right,Function.comp_apply,Fin.rev_rev]

end SymPlGH.TwoSorted.NativeSourceOneRoster
