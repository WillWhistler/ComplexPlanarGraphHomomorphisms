module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeExchangedSiteWord
public import SymPlGH.Problem.NativeSeam.NativeSeamPieceRelabel
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSignedOrder

/-!
# Actual marked coupons in the exchanged checkerboard order

The new site word names existing ports of the original marked
site circuit. No internal edges or marks change. Signed and
trace coupons keep their original words and graphs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable (input : PlaneInput)
    (well : (publicBlockFaceMap input).WellFormed)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input) (v : PublicExteriorSite input) (n : ℕ)
    (count : (checkerboardArmWord (checkerboardPrintedSiteRow input v)).length = n+1)
    (place : Fin (n+1) ≃ CheckerboardPrintedArms input v)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {grade leaf : R.PortCurrent}
    (site : MarkedRectangularOperator R Fin.elim0 (checkerboardSiteShore (shoreSide v) false n)
      Fin.elim0 (checkerboardSiteCurrent grade leaf n))

abbrev BlackFaceNativeExchangedPieces.original := checkerboardNativeSitePiece input well success seed v n count site
open BlackFaceNativeExchangedPieces
abbrev BlackFaceNativeExchangedPieces.names := checkerboardNativeExchangedSiteNames input well success seed v n count place

/-- Keep the actual charged site and its drawing, naming its
ordered ports by the compensated arm and leaf chart. -/
def checkerboardNativeExchangedSitePiece : NativeOrderedRailPiece R
    (CheckerboardSiteRailSlot input v)
    (checkerboardNativeWireShore input success ∘ checkerboardNativeSocketWire input success seed (.inl v)) :=
  (original input well success seed v n count site).relabelSockets (names input well success seed v n count place)
    (checkerboardNativeExchangedSiteNames_shore input well success seed v n count place)

abbrev BlackFaceNativeExchangedPieces.piece := checkerboardNativeExchangedSitePiece input well success seed v n count place site

/-- The exchanged site piece has the same input diagram as the site. -/
@[simp] theorem checkerboardNativeExchangedSitePiece_input :
    (piece input well success seed v n count place site).gadget.input = site.gadget.input := by
  change (original input well success seed v n count site).gadget.input = site.gadget.input
  unfold original checkerboardNativeSitePiece
  exact NativeOrderedRailPiece.nameSockets_input site.gadget _ _

private theorem cast_rotate {a b : ℕ} (width : a = b) (i : Fin a) :
    finCongr width (finRotate a i) = finRotate b (finCongr width i) := by
  subst b
  rfl

variable (e : PublicNegativeEdge input success) {right_grade left_grade : R.PortCurrent}
    (edge : MarkedRectangularOperator R (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)
      (fun _ : Fin 1 => right_grade) (fun _ : Fin 1 => left_grade))

abbrev BlackFaceNativeExchangedPieces.signed := checkerboardNativeSignedPiece input success seed e right_grade left_grade edge

/-- The signed-wire coupon already follows the exchanged rotation
at exactly its original addresses. -/
theorem checkerboardNativeSignedPiece_order_next_after_exchange (i : Fin (signed input success seed e edge).width) :
    checkerboardNativeSocketDart input success seed (.inr (.inl e))
      ((signed input success seed e edge).order (finRotate (signed input success seed e edge).width i)) =
      checkerboardNativeExchangedRotation input success seed
        (checkerboardNativeSocketDart input success seed (.inr (.inl e)) ((signed input success seed e edge).order i)) := by
  let socket := checkerboardNativeSocketDart input success seed (.inr (.inl e))
  let G := signed input success seed e edge
  let flip := checkerboardNativeDartRailExchange input success
  have noChange (b : Bool) : flip (socket b) = socket b :=
    checkerboardNativeDartRailExchange_socket input success seed (.inr (.inl e)) b
  have turns := checkerboardNativeSignedPiece_order_next input success seed e edge i
  change _ = flip ((checkerboardNativeRotationRows input success seed).rotation (flip (socket (G.order i))))
  rw [noChange]
  exact (congrArg flip turns).symm.trans (noChange (G.order (finRotate G.width i))) |>.symm

variable (f : CheckerboardNativeFace input seed)
    (current : Fin (checkerboardNativeFaceWidth input seed f*2) → R.PortCurrent)
    (trace : MarkedRectangularOperator R (fun _ : Fin (checkerboardNativeFaceWidth input seed f*2) => false)
      Fin.elim0 current Fin.elim0)

abbrev BlackFaceNativeExchangedPieces.face := checkerboardNativeFacePiece input success seed f current trace

/-- The existing trace has its original pin order after the
consistent geometry exchange. -/
theorem checkerboardNativeFacePiece_order_next_after_exchange (i : Fin (face input success seed f current trace).width) :
    checkerboardNativeSocketDart input success seed (.inr (.inr f))
      ((face input success seed f current trace).order (finRotate (face input success seed f current trace).width i)) =
      checkerboardNativeExchangedRotation input success seed
        (checkerboardNativeSocketDart input success seed (.inr (.inr f)) ((face input success seed f current trace).order i)) :=
  checkerboardNativeFaceOrder_next_after_exchange input success seed f i

end SymPlGH.Record
