module

public import SymPlGH.Problem.Mixed.MixedEntrancePaidLegality
public import SymPlGH.Problem.Mixed.MixedEntranceSourceWord

/-!
# Current balance on the printed mixed old seams

The two sides of each signed comparison read the original source and
transported target currents, with the input reversed at its native
bend and physical cap. Each direct host cancels at its original two
old coupons without a new midpoint coupon.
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

local notation "W" => mixedSignedComparisonWidths roster first last same
local notation "state" => fun e => roster.comparisonState (first e) (last e) (same e)

private abbrev sourceArity (e : E) : ((state) e).arity = W (e,true)+W (e,false) := rfl

variable (J : ∀ e, EntranceCompletion DL DR (roster.comparisonState (first e) (last e) (same e)))

variable (old : ∀ v, NativeOrderedRailPiece R (MixedEntrancePort G (mixedSignedComparisonWidths roster first last same)
    (.inl v))
  (mixedEntranceRailShore A row (mixedSignedComparisonWidths roster first last same) J
    (fun e => (rfl : (roster.comparisonState (first e) (last e) (same e)).arity = _)) ∘
    mixedEntranceSeam G (mixedSignedComparisonWidths roster first last same) (.inl v)))

local notation "shape" => fun (e : E) => (rfl : ((state) e).arity = W (e,true)+W (e,false))
local notation "N" => mixedEntranceGraph A row W J (shape) old
local notation "ends" => mixedEntranceEnds G W
local notation "order[" e "]" => mixedEntranceComparisonPortNumber A row W (shape) e
local notation "capOrder[" e "]" => comparisonPortNumber A.strip (.inl e) (row e) (mixedEntranceWidth W) ((shape) e)
local notation "wire[" e "," b "," i "]" => (.inl (.inl ⟨(e,b),i⟩) : MixedEntranceRail (H := H) W)

private theorem old_comparison_current (e : E) (b : Bool) (i : Fin (W (e,b))) :
    (mixedEntranceComparisonPiece A row W J (shape) e).socketCurrent (.inr ⟨b,i⟩) =
      (J e).owner.placed.gadget.portCurrent (order[e] (.inr ⟨b,i⟩)) :=
  ResidueBoundaryGadget.castMarkedWord_current _ _ _

/-- The signed source seam is neutral when the actual retained
source socket reads the signed cut current on its original old lane. -/
theorem mixedEntranceSignedSource_currentNeutral (e : E)
    (orientation : (row e).reverseCap = (A.row (.inr (.inl e))).reverseCap)
    (i : Fin (before[e]).arity)
    (source_read : R.CurrentNeutral ((before[e]).word i)
      ((old (G.src (.inl e))).socketCurrent ⟨⟨(.inl e,false),i⟩,rfl⟩ - (before[e]).currents i)) :
    let wire := wire[e,false,i]
    R.CurrentNeutral ((N).side wire) ((N).endCurrent (ends) R wire false + (N).endCurrent (ends) R wire true) := by
  intro wire
  let q : Fin ((state) e).arity := Fin.natAdd (after[e]).arity i.rev
  have back : (row e).reverseCap (comparisonArm G (.inl e) false) = true := by
    rw [orientation,A.reverseCap_of_dart]
    rfl
  have position : order[e] (.inr ⟨false,i⟩) = Fin.natAdd 4 q := by
    change capOrder[e] (.inr ⟨false,i⟩) = _
    rw [comparisonPortNumber_oldLast,back]
    rfl
  have word : ((state) e).word q = (before[e]).word i := by
    change Fin.append (after[e]).word ((before[e]).word ∘ Fin.rev) q = _
    simp only [q,Fin.append_right,Function.comp_apply,Fin.rev_rev]
  have charge : ((state) e).currents q = -(before[e]).currents i := by
    change Fin.append (after[e]).currents (fun k => -(before[e]).currents k.rev) q = _
    simp only [q,Fin.append_right,Fin.rev_rev]
  have targetRead := (J e).owner.placed.exit q
  change R.CurrentNeutral (((state) e).word q)
    ((J e).owner.placed.gadget.portCurrent (Fin.natAdd 4 q) - ((state) e).currents q) at targetRead
  rw [word,charge,sub_neg_eq_add] at targetRead
  change R.CurrentNeutral (mixedEntranceRailShore A row W J (shape) wire[e,false,i])
    ((old (G.src (.inl e))).socketCurrent ⟨⟨(.inl e,false),i⟩,rfl⟩ +
      (mixedEntranceComparisonPiece A row W J (shape) e).socketCurrent (.inr ⟨false,i⟩))
  rw [mixedEntranceRailShore_signedSource A row roster first last same J e orientation i,old_comparison_current,position]
  convert R.currentNeutral_add ((before[e]).word i) source_read targetRead using 1
  abel

/-- The other signed seam uses the comparison's own transported
target cut and the negative catalogue current at the retained input. -/
theorem mixedEntranceSignedTarget_currentNeutral (e : E)
    (orientation : (row e).reverseCap = (A.row (.inr (.inl e))).reverseCap)
    (i : Fin (after[e]).arity)
    (targetRead : R.CurrentNeutral ((after[e]).word i)
      ((old (G.dst (.inl e))).socketCurrent ⟨⟨(.inl e,true),i⟩,rfl⟩ + (after[e]).currents i)) :
    let wire := wire[e,true,i]
    R.CurrentNeutral ((N).side wire) ((N).endCurrent (ends) R wire false + (N).endCurrent (ends) R wire true) := by
  intro wire
  let q : Fin ((state) e).arity := Fin.castAdd (before[e]).arity i
  have back : (row e).reverseCap (comparisonArm G (.inl e) true) = false := by
    rw [orientation,A.reverseCap_of_dart]
    rfl
  have position : order[e] (.inr ⟨true,i⟩) = Fin.natAdd 4 q := by
    change capOrder[e] (.inr ⟨true,i⟩) = _
    rw [comparisonPortNumber_oldFirst,back]
    rfl
  have word : ((state) e).word q = (after[e]).word i := Fin.append_left _ _ _
  have charge : ((state) e).currents q = (after[e]).currents i := by
    change Fin.append (after[e]).currents (fun k => -(before[e]).currents k.rev) q = _
    exact Fin.append_left _ _ _
  have source_read := (J e).owner.placed.exit q
  change R.CurrentNeutral (((state) e).word q)
    ((J e).owner.placed.gadget.portCurrent (Fin.natAdd 4 q) - ((state) e).currents q) at source_read
  rw [word,charge] at source_read
  have shore : mixedEntranceRailShore A row W J (shape) wire[e,true,i] = (after[e]).word i := by
    change shoreSide ((J e).owner.placed.gadget.ports (order[e] (.inr ⟨true,i⟩))) = _
    first | rw [position,(J e).owner.placed.gadget.typed] | (rw [position]; dsimp only; rw [(J e).owner.placed.gadget.typed])
    exact (Fin.append_right _ _ _).trans word
  change R.CurrentNeutral (mixedEntranceRailShore A row W J (shape) wire[e,true,i])
    ((mixedEntranceComparisonPiece A row W J (shape) e).socketCurrent (.inr ⟨true,i⟩) +
      (old (G.dst (.inl e))).socketCurrent ⟨⟨(.inl e,true),i⟩,rfl⟩)
  rw [shore,old_comparison_current,position]
  convert R.currentNeutral_add ((after[e]).word i) source_read targetRead using 1
  abel

/-- The physical host has its two original opposite currents on
its singleton left ports. It has no added comparison or bank terms. -/
theorem mixedEntranceHost_currentNeutral (h : H) (charge : R.PortCurrent)
    (source_read : R.CurrentNeutral false
      ((old (G.src (.inr h))).socketCurrent ⟨⟨(.inr h,false),(0 : Fin 1)⟩,rfl⟩ - charge))
    (targetRead : R.CurrentNeutral false
      ((old (G.dst (.inr h))).socketCurrent ⟨⟨(.inr h,true),(0 : Fin 1)⟩,rfl⟩ + charge)) :
    let wire : MixedEntranceRail (H := H) W := .inr h
    R.CurrentNeutral ((N).side wire) ((N).endCurrent (ends) R wire false + (N).endCurrent (ends) R wire true) := by
  intro wire
  change R.CurrentNeutral false
    ((old (G.src (.inr h))).socketCurrent ⟨⟨(.inr h,false),(0 : Fin 1)⟩,rfl⟩ +
      (old (G.dst (.inr h))).socketCurrent ⟨⟨(.inr h,true),(0 : Fin 1)⟩,rfl⟩)
  convert R.currentNeutral_add false source_read targetRead using 1
  abel

end SymPlGH.TwoSorted.NativeSourceOneRoster
