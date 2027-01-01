module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeExchangedSitePairing
public import SymPlGH.Bridge.RotationContourNoncrossing

/-!
# Read all original arms in the exchanged site cycle

Each three-step return at a site goes through the newly paired
leaf. Listing these returns from a first arm gives a complete
indexed order of the original arm occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.TwoSorted
open PlanarHom.PlanarityLRRealization PlanarHom.FinitePermutationReturnWords
open SymPlGH.Bridge.RotationContour (finRotate_value)
open scoped Classical

variable (input : PlaneInput)
    (success : (numberedCheckerboardProgram.run
      (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
    (seed : PublicBlackDart input) (v : PublicExteriorSite input)

private abbrev oldRows := checkerboardNativeRotationRows input success seed
private abbrev flip := checkerboardNativeDartRailExchange input success
private abbrev newRotation := checkerboardNativeExchangedRotation input success seed
private abbrev dart := checkerboardNativeSocketDart input success seed (.inl v)
private abbrev SiteTurn := checkerboardExchangedSiteRotation input success seed v
abbrev BlackFaceNativeExchangedArmOrder.Arm := CheckerboardPrintedArms input v
open BlackFaceNativeExchangedArmOrder
private abbrev Slot := CheckerboardSiteRailSlot input v

variable (well : (publicBlockFaceMap input).WellFormed)
abbrev BlackFaceNativeExchangedArmOrder.firstLeaf := checkerboardExchangedSiteLeafPair input success seed v well
abbrev BlackFaceNativeExchangedArmOrder.oldLeaf := checkerboardPrintedArmLeafPair input well success v

/-- Follow the complete three-port return to the next literal arm. -/
def checkerboardExchangedSiteArmRotation : Equiv.Perm (Arm input v) :=
  (firstLeaf input success seed v well).trans (oldLeaf input success v well).symm

private abbrev armTurn := checkerboardExchangedSiteArmRotation input success seed v well

private theorem armBlock (a : Arm input v) :
    (SiteTurn input success seed v ^ 3) (.inl a) = .inl (armTurn input success seed v well a) := by
  let turn := SiteTurn input success seed v
  change turn (turn (turn (.inl a))) = _
  exact (congrArg (fun p => turn (turn p)) (checkerboardExchangedSiteRotation_arm input success seed v well a)).trans
    ((congrArg turn (checkerboardExchangedSiteRotation_leaf_zero input success seed v _)).trans
      (checkerboardExchangedSiteRotation_leaf_one input success seed v well _))

end SymPlGH.Record
