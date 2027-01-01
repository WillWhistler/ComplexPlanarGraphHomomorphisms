module

public import SymPlGH.Problem.Cyclic.CyclicFramedHostCoupons
public import SymPlGH.Problem.BlackFace.BlackFaceCyclicSignedArms
public import SymPlGH.Problem.Marked.MarkedChargedCodeReader
public import SymPlGH.Problem.OpenedCheckerboardLeaf

/-!
# Open readers of the cyclic signed arms

A charged through arm keeps its original colour and current. The
neutral side branch exposes the live class label at the same
colour. Turning the two through arms gives the opposite direction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
local notation "one[" x "]" => (fun _ : Fin 1 => x)
local notation "Colour" => (Fin q ⊕ Fin q)

private abbrev Left := (Nat.gcd_dvd_left D.leftFramedOrder entry).trans C.leftDivides
private abbrev Right := (Nat.gcd_dvd_left D.rightFramedOrder entry).trans C.rightDivides
private abbrev Weight := (((q : D.presentation.field.K)^2)^2)
private abbrev Grade := ((2 : ℕ) : (localPalette D entry).PortCurrent)

private theorem unchangedBlock (i j : Fin q) :
    D.presentation.block i j = (1 : D.presentation.field.K) * (RingHom.id _) (D.presentation.block i j) :=
  (one_mul _).symm

private theorem singleWord (pins : Fin 1 → Colour) : one[pins 0] = pins :=
  funext fun i => congrArg pins (Fin.eq_zero i).symm

end SymPlGH.TwoSorted.FramedCyclicPresentation
