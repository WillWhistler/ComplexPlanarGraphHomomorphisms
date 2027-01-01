module

public import SymPlGH.Problem.Mixed.MixedEntranceSourceWord

/-!
# Read the target word at the same signed comparison

The literal target cut uses the forward lane after that comparison.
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

local notation "W" => mixedSignedComparisonWidths roster first last same
local notation "state" => fun e => roster.comparisonState (first e) (last e) (same e)

abbrev MixedEntranceTargetWord.sourceArity (e : E) : ((state) e).arity = W (e,true)+W (e,false) := rfl
open MixedEntranceTargetWord

variable (J : ∀ e, EntranceCompletion DL DR (roster.comparisonState (first e) (last e) (same e)))

/-- A signed target reads the comparison's actual other
source-one word, with the original positive fine lane. -/
theorem mixedEntranceRailShore_signedTarget (e : E)
    (orientation : (row e).reverseCap = (A.row (.inr (.inl e))).reverseCap)
    (i : Fin (after[e]).arity) :
    mixedEntranceRailShore A row W J (sourceArity roster first last same) (.inl (.inl ⟨(e,true),i⟩)) =
      (after[e]).word i := by
  let coordinate := comparisonPortNumber A.strip (.inl e) (row e) (mixedEntranceWidth W)
    (sourceArity roster first last same e)
  have forward : (row e).reverseCap (comparisonArm G (.inl e) true) = false := by
    rw [orientation,A.reverseCap_of_dart]
    rfl
  have position : coordinate (.inr ⟨true,i⟩) = Fin.natAdd 4 (Fin.castAdd (before[e]).arity i) := by
    change comparisonPortNumber A.strip (.inl e) (row e) (mixedEntranceWidth W)
      (sourceArity roster first last same e) (.inr ⟨true,i⟩) = _
    rw [comparisonPortNumber_oldFirst,forward]
    rfl
  change shoreSide ((J e).owner.placed.gadget.ports (coordinate (.inr ⟨true,i⟩))) = _
  first | rw [position,(J e).owner.placed.gadget.typed,operatorContour,Fin.append_right] | (rw [position]; dsimp only; rw [(J e).owner.placed.gadget.typed, operatorContour, Fin.append_right])
  exact Fin.append_left _ _ _

end SymPlGH.TwoSorted.NativeSourceOneRoster
