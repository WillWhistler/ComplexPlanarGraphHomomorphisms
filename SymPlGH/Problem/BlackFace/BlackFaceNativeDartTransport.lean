module

public import SymPlGH.Problem.BlackFace.BlackFaceNumberedRibbons
public import SymPlGH.Problem.BlackFace.BlackFaceNativeClippedRails
public import PlanarHom.PlanarityLRRealizationRotationSystem

/-!
# Directed occurrences of the numbered checkerboard rails

The site end has direction true in the skeleton graph.
The numeric map uses direction false there. The wire itself
always keeps its original signed-edge or black-corner address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.TwoSorted
open PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input)

abbrev BlackFaceNativeDartTransport.Wire := CheckerboardNativeWire input success
open BlackFaceNativeDartTransport
abbrev BlackFaceNativeDartTransport.Extra := checkerboardNativeRibbonExtra input success
abbrev BlackFaceNativeDartTransport.system := checkerboardNativeRibbonSystem input success
abbrev BlackFaceNativeDartTransport.width := (checkerboardLeftRailCount input + checkerboardRightRailCount input)*2

def BlackFaceNativeDartTransport.flipBit : Equiv.Perm Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

/-- The ribbon darts are the directed occurrences of the wires. -/
def checkerboardRibbonDirectedDart : VariableRibbonDart (Extra input success) ≃ Dart (Wire input success) :=
  (checkerboardRibbonDart input success).trans ((Equiv.refl _).prodCongr flipBit)

/-- The directed dart of the mate of a ribbon dart is the reverse of its directed dart. -/
theorem checkerboardRibbonDirectedDart_mate (d : VariableRibbonDart (Extra input success)) :
    checkerboardRibbonDirectedDart input success ((system input success).right d) =
      reversePerm (Wire input success) (checkerboardRibbonDirectedDart input success d) := by
  change ((Equiv.refl (Wire input success)).prodCongr flipBit)
    (checkerboardRibbonDart input success ((system input success).right d)) = _
  rw [checkerboardRibbonDart_mate]
  rfl

/-- The host vertex is the exact original coupon of that native
socket. This uses the same pairing of socket names as the writer. -/
theorem checkerboardRibbonDirectedDart_host (d : VariableRibbonDart (Extra input success)) :
    ((checkerboardNativeRailSkeleton input success seed).dartPair
      (checkerboardRibbonDirectedDart input success d)).1 =
      (checkerboardNativeSocketOfRibbon input success seed d).1 := by
  let p := checkerboardNativeSocketOfRibbon input success seed d
  have read : checkerboardNativeSocketEnds input success seed p = checkerboardRibbonDart input success d :=
    (checkerboardNativeSocketEnds input success seed).apply_symm_apply _
  have compare :
      checkerboardNativeSocketDart input success seed p.1 p.2 =
        checkerboardRibbonDirectedDart input success d :=
    congrArg (fun e : Wire input success × Bool => (e.1,!e.2)) read
  rw [← compare]
  exact checkerboardNativeSocketDart_host input success seed p.1 p.2

/-- Keep the actual consecutive numeric positions of the two ends
of each physical wire in the numbered rotation. -/
def checkerboardNativeDirectedNumber : Dart (Wire input success) ≃ Fin (width input) :=
  (checkerboardRibbonDirectedDart input success).symm.trans (checkerboardRibbonDartNumber input success)

/-- The directed number of the directed dart of a ribbon dart is the ribbon dart number. -/
@[simp] theorem checkerboardNativeDirectedNumber_ribbon (d : VariableRibbonDart (Extra input success)) :
    checkerboardNativeDirectedNumber input success (checkerboardRibbonDirectedDart input success d) =
      checkerboardRibbonDartNumber input success d := by
  rw [checkerboardNativeDirectedNumber,Equiv.trans_apply,Equiv.symm_apply_apply]

abbrev BlackFaceNativeDartTransport.directed := checkerboardRibbonDirectedDart input success

/-- The literal numbered rotation transported to the rail graph's
directed edge names. -/
def checkerboardNativeDirectedRotation : Equiv.Perm (Dart (Wire input success)) :=
  (directed input success).symm.trans ((system input success).left.trans (directed input success))

/-- The directed rotation acts on ribbon darts as the ribbon rotation. -/
@[simp] theorem checkerboardNativeDirectedRotation_ribbon (d : VariableRibbonDart (Extra input success)) :
    checkerboardNativeDirectedRotation input success (directed input success d) =
      directed input success ((system input success).left d) := by
  unfold checkerboardNativeDirectedRotation
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]

end SymPlGH.Record
