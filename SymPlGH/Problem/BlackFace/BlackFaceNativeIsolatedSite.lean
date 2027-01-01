module

public import SymPlGH.Problem.Native.NativeNeutralBoundarySeal
public import SymPlGH.Problem.BlackFace.BlackFaceOriginalMarkedSite
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeamPieces

/-!
# Isolated original sites in the native checkerboard

A zero-degree original site has no signed arm or matrix rail.
Its nullary coupon is exactly the original marked point, closed
under the residue law at that vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
    (input : SeededCheckerboardInput P)

abbrev BlackFaceNativeIsolatedSite.graph := input.source.graph
open BlackFaceNativeIsolatedSite
abbrev BlackFaceNativeIsolatedSite.degree (v : PublicExteriorSite (graph input)) :=
  v.elim (graph input).val.leftDegree (graph input).val.rightDegree

/-- An isolated site has no rail slots. -/
theorem checkerboardSiteRailSlot_isEmpty (v : PublicExteriorSite (graph input))
    (isolated : degree input v = 0) :
    IsEmpty (CheckerboardSiteRailSlot (graph input) v) := by
  let empty_corner (b : Bool) : IsEmpty (CheckerboardSiteCorners (graph input) v b) :=
    Fintype.card_eq_zero_iff.mp (by
      rw [checkerboardSiteCorners_card (graph input) input.success v b]
      change degree input v / 2 = 0
      rw [isolated])
  exact ⟨fun p => match p with
    | .inl k => (empty_corner (shoreSide v)).false k
    | .inr (k,_) => (empty_corner true).false k⟩

abbrev markedPoint (v : PublicExteriorSite (graph input)) :=
  PlacedUnaryField.ofWord R (shoreSide v) (checkerboardOriginalMarkedWord P input v)

theorem neutral_point (legal : R.Law input.source)
    (v : PublicExteriorSite (graph input)) (isolated : degree input v = 0) (i : Fin 1) :
    R.CurrentNeutral (shoreSide v) ((markedPoint R input v).gadget.portCurrent i) := by
  have exactGrade := checkerboardOriginalMarkedGrade_eq_degree P R input legal v
  change (_ : ZMod (R.shoreOrder (shoreSide v))) = (degree input v : ℕ) at exactGrade
  rw [isolated,Nat.cast_zero] at exactGrade
  have charge := (markedPoint R input v).compensated.trans exactGrade
  rw [neg_eq_zero] at charge
  have atRoot : i = 0 := Fin.eq_zero i
  subst i
  cases v with
  | inl v => exact ((markedPoint R input (.inl v)).gadget.unaryCurrent_left).symm.trans charge
  | inr v => exact ((markedPoint R input (.inr v)).gadget.unaryCurrent_right).symm.trans charge

/-- The empty rail word has the original marked point as an
actual legal native coupon. -/
def checkerboardNativeIsolatedSite (legal : R.Law input.source)
    (v : PublicExteriorSite (graph input)) (isolated : degree input v = 0) :
    NativeOrderedRailPiece R (CheckerboardSiteRailSlot (graph input) v)
      (checkerboardNativeWireShore (graph input) input.success ∘
        checkerboardNativeSocketWire (graph input) input.success input.seed (.inl v)) := by
  letI := checkerboardSiteRailSlot_isEmpty input v isolated
  exact NativeOrderedRailPiece.nameSockets
    ((markedPoint R input v).gadget.sealNeutralBoundary (neutral_point R input legal v isolated))
    (Equiv.equivOfIsEmpty _ _) (funext fun i => i.elim0)

/-- The isolated native site has as input the placed unary field of its original mark word. -/
theorem checkerboardNativeIsolatedSite_input (legal : R.Law input.source)
    (v : PublicExteriorSite (graph input)) (isolated : degree input v = 0) :
    (checkerboardNativeIsolatedSite R input legal v isolated).gadget.input =
      (PlacedUnaryField.ofWord R (shoreSide v) (checkerboardOriginalMarkedWord P input v)).gadget.input := by
  unfold checkerboardNativeIsolatedSite
  rw [NativeOrderedRailPiece.nameSockets_input]
  rfl

end SymPlGH.Record
