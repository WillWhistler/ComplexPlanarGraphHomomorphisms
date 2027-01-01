module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeExchangedPieces

/-!
# Currents at the checkerboard sockets

A site has its arm grade at each signed socket and the
opposite leaf grades at each paired face visit. The
signed and trace inputs contribute with the opposite
sign of their operator input grade.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOrderedRailPiece

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {Socket : Type} {side : Socket → Bool} {word : Fin n → Bool}

/-- After naming ports by `order`, the current at socket `p` is the port current at `order⁻¹ p`. -/
theorem nameSockets_current (G : ResidueBoundaryGadget R word) (order : Fin n ≃ Socket)
    (typed : word = side ∘ order) (p : Socket) :
    (nameSockets G order typed).socketCurrent p = G.portCurrent (order.symm p) :=
  ResidueBoundaryGadget.castMarkedWord_current typed G _

/-- After naming ports by `order`, the current at socket `order i` is the port current at `i`. -/
theorem nameSockets_current_at (G : ResidueBoundaryGadget R word) (order : Fin n ≃ Socket)
    (typed : word = side ∘ order) (i : Fin n) :
    (nameSockets G order typed).socketCurrent (order i) = G.portCurrent i :=
  (nameSockets_current G order typed (order i)).trans (congrArg G.portCurrent (order.symm_apply_apply i))

end SymPlGH.TwoSorted.NativeOrderedRailPiece

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.TwoSorted
open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The declared current of the site output in its named role. -/
def checkerboardNativeSiteSocketGrade {input : PlaneInput} {v : PublicExteriorSite input}
    (arm leaf : R.PortCurrent) : CheckerboardSiteRailSlot input v → R.PortCurrent
  | .inl _ => arm
  | .inr (_,k) => if k = 0 then leaf else -leaf

variable (input : PlaneInput)
    (well : (publicBlockFaceMap input).WellFormed)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)
    (v : PublicExteriorSite input) (n : ℕ)
    (count : (checkerboardArmWord (checkerboardPrintedSiteRow input v)).length = n+1)
    (place : Fin (n+1) ≃ CheckerboardPrintedArms input v)
    {arm leaf : R.PortCurrent}
    (site : MarkedRectangularOperator R Fin.elim0 (checkerboardSiteShore (shoreSide v) false n)
      Fin.elim0 (checkerboardSiteCurrent arm leaf n))

private abbrev exchanged := checkerboardNativeExchangedSitePiece input well success seed v n count place site
abbrev BlackFaceNativeSocketCurrent.word := checkerboardNativeExchangedSiteWord input well success seed v n count place
open BlackFaceNativeSocketCurrent

local notation "one[" a "]" => (fun _ : Fin 1 => a)

variable (e : PublicNegativeEdge input success) {right_grade left_grade : R.PortCurrent}
    (signed : MarkedRectangularOperator R one[true] one[false] one[right_grade] one[left_grade])

/-- A signed wire enters on the right and exits on the left. -/
theorem checkerboardNativeSignedPiece_socketGrade (b : Bool) :
    R.CurrentNeutral (!b)
      ((checkerboardNativeSignedPiece input success seed e right_grade left_grade signed).socketCurrent b -
        (if b then left_grade else -right_grade)) := by
  rw [checkerboardNativeSignedPiece_socketCurrent]
  cases b
  · have index : finTwoEquiv.symm false = Fin.castAdd 1 (0 : Fin 1).rev := by decide
    rw [index]
    simpa only [Bool.not_false,Bool.false_eq_true,ite_false,sub_neg_eq_add] using signed.entry (0 : Fin 1)
  · have index : finTwoEquiv.symm true = Fin.natAdd 1 (0 : Fin 1) := by decide
    rw [index]
    exact signed.exit (0 : Fin 1)

variable (f : CheckerboardNativeFace input seed)
    (current : Fin (checkerboardNativeFaceWidth input seed f*2) → R.PortCurrent)
    (trace : MarkedRectangularOperator R (fun _ : Fin (checkerboardNativeFaceWidth input seed f*2) => false)
      Fin.elim0 current Fin.elim0)

/-- The original visit and rail give the logical input index of
the face operator. Its physical boundary has reverse order. -/
theorem checkerboardNativeFacePiece_socketGrade (j : Fin (checkerboardNativeFaceWidth input seed f))
    (rail : Fin 2) :
    R.CurrentNeutral false
      ((checkerboardNativeFacePiece input success seed f current trace).socketCurrent (j,rail) +
        current (finProdFinEquiv (j,rail))) := by
  unfold checkerboardNativeFacePiece
  rw [NativeOrderedRailPiece.nameSockets_current]
  have place : ((Fin.revPerm.trans finProdFinEquiv.symm).symm (j,rail)) =
      Fin.castAdd 0 (finProdFinEquiv (j,rail)).rev := Fin.ext rfl
  rw [place]
  exact trace.entry (finProdFinEquiv (j,rail))

end SymPlGH.Record
