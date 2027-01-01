module

public import SymPlGH.Source.Numeric.NumericSignedChargeFreshOffsetProgram
public import SymPlGH.Core.Finite.FiniteGroupSignedChargeIndexedChain
public import Mathlib.Tactic

/-!
# Finite assignments for signed charge-gate packets

The packet's declared variable count is the number of pre-existing
variables plus the lengths of its consecutive fresh intervals. A
finite CSP assignment extends to a natural-indexed function by using
the supplied outside values after that count. This converts the
joint extension theorem to the finite assignment space used by CSP.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Core.RankedRootedTree
open scoped Classical
open scoped BigOperators

abbrev FiniteGroupSignedGatePacketFiniteCount.Request := (ℕ × ℕ) × List (ℕ × Bool)
open FiniteGroupSignedGatePacketFiniteCount

/-- The declared variable count of a signed charge packet. -/
noncomputable def signedChargePacketVariableCount
    (base : ℕ) (requests : List Request) : ℕ :=
  numericSignedChargeTotalFreshProgram.run
    (base, requests.map Prod.snd)

/-- The packet's declared range contains every pre-existing base
variable. -/
theorem signedChargePacketVariableCount_base_le
    (base : ℕ) (requests : List Request) :
    base ≤ signedChargePacketVariableCount base requests := by
  simp only [signedChargePacketVariableCount,
    numericSignedChargeTotalFreshProgram_run]
  omega

/-- Interpret a finite assignment on all natural indices, using the
fixed outside assignment beyond the CSP variable range. -/
noncomputable def signedChargePacketLift
    {G : Type} (outside : ℕ → G)
    (base : ℕ) (requests : List Request)
    (assignment : Fin (signedChargePacketVariableCount
      base requests) → G) (position : ℕ) : G :=
  if h : position < signedChargePacketVariableCount
      base requests then
    assignment ⟨position, h⟩
  else outside position

/-- Below the packet variable count, the lifted assignment agrees with the assignment. -/
@[simp] theorem signedChargePacketLift_lt
    {G : Type} (outside : ℕ → G)
    (base : ℕ) (requests : List Request)
    (assignment : Fin (signedChargePacketVariableCount
      base requests) → G)
    (position : ℕ)
    (hposition : position < signedChargePacketVariableCount
      base requests) :
    signedChargePacketLift outside base requests
        assignment position =
      assignment ⟨position, hposition⟩ := by
  simp [signedChargePacketLift, hposition]

/-- From the packet variable count on, the lifted assignment takes the outside values. -/
@[simp] theorem signedChargePacketLift_outside
    {G : Type} (outside : ℕ → G)
    (base : ℕ) (requests : List Request)
    (assignment : Fin (signedChargePacketVariableCount
      base requests) → G)
    (position : ℕ)
    (hposition : signedChargePacketVariableCount
      base requests ≤ position) :
    signedChargePacketLift outside base requests
        assignment position = outside position := by
  simp [signedChargePacketLift, Nat.not_lt.mpr hposition]

/-- Restrict a natural-indexed assignment to the packet's finite
variable range. -/
def signedChargePacketRestrict
    {G : Type} (base : ℕ) (requests : List Request)
    (assignment : ℕ → G) :
    Fin (signedChargePacketVariableCount base requests) → G :=
  fun position => assignment position.val

/-- Restricting a lifted assignment recovers it. -/
@[simp] theorem signedChargePacketRestrict_lift
    {G : Type} (outside : ℕ → G)
    (base : ℕ) (requests : List Request)
    (assignment : Fin (signedChargePacketVariableCount
      base requests) → G) :
    signedChargePacketRestrict base requests
      (signedChargePacketLift outside base requests
        assignment) = assignment := by
  funext position
  simp [signedChargePacketRestrict]

end SymPlGH.Bridge
