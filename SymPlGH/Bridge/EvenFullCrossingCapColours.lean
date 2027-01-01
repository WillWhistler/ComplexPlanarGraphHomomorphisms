module

public import SymPlGH.Source.EvenFullCrossingCapSchedule
public import SymPlGH.Bridge.FixedPairingVocabulary

/-!
# Colours forced by the even full-crossing cap chain

The adjacent twisted caps impose one involution equation between
successive designated slot colours `0,...,k-2`. It leaves the last slot
colour free and restricts an arbitrary source weight to an alternating
tuple.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source

/-- Colour carried by one literal cyclic leg of the full-crossing
point: the first half carries designated colours and the second half
their involutes. -/
def fullCrossingLegColour {d k : ℕ}
    (sigma : ColourInvolution d)
    (colours : Fin k → Domain d)
    (port : Fin (2 * k)) : Domain d :=
  if h : port.val < k then
    colours ⟨port.val, h⟩
  else sigma.perm (colours ⟨port.val - k, by
    have := port.isLt
    omega⟩)

/-- The literal upper leg of a full-crossing slot. -/
def fullCrossingUpperPort (k : ℕ)
    (slot : Fin k) : Fin (2 * k) :=
  ⟨k + slot.val, by have := slot.isLt; omega⟩

/-- A lower leg of the full crossing carries the colour of its slot. -/
@[simp] theorem fullCrossingLegColour_lower
    {d k : ℕ} (sigma : ColourInvolution d)
    (colours : Fin k → Domain d) (slot : Fin k) :
    fullCrossingLegColour sigma colours
      (fullCrossingLowerPort k slot) = colours slot := by
  simp [fullCrossingLegColour, fullCrossingLowerPort]

/-- An upper leg of the full crossing carries the permuted colour of its slot. -/
@[simp] theorem fullCrossingLegColour_upper
    {d k : ℕ} (sigma : ColourInvolution d)
    (colours : Fin k → Domain d) (slot : Fin k) :
    fullCrossingLegColour sigma colours
      (fullCrossingUpperPort k slot) =
        sigma.perm (colours slot) := by
  have hnot : ¬k + slot.val < k := by omega
  simp [fullCrossingLegColour, fullCrossingUpperPort, hnot]

end SymPlGH.Bridge
