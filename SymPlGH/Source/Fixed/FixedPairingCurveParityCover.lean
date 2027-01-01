module

public import SymPlGH.Source.Fixed.FixedPairingCurveEffectiveRoots
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Numeric parity double cover of physical fixed-pairing curves

A lifted state is one actual flag together with a bit recording the
parity of local mate passes. Physical edges preserve the bit; local
mates flip it; a boundary flag has no local mate move. Transporting
these two finite transitions to `Fin (flag_count * 2)` makes them inputs
to the bounded `MapCode` reachability closure. This is
the finite state space for an effective curve-colour phase constructor.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

variable {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code)

/-- The physical edge move carries the parity bit unchanged. -/
def FixedPortPairing.edgeParityState :
    (pairing : FixedPortPairing code) →
    Fin code.flag_count × Bool → Fin code.flag_count × Bool :=
  fun _pairing state => (code.pairing state.1, state.2)

/-- The local mate move flips the parity bit at vertex ports and
fixes an outer boundary flag and its bit. -/
def FixedPortPairing.mateParityState :
    Fin code.flag_count × Bool → Fin code.flag_count × Bool :=
  fun state =>
    (pairing.effectiveMateFlag hwell state.1,
      match code.attach state.1 with
      | .inl _ => !state.2
      | .inr _ => state.2)

/-- The edge parity step follows the pairing and keeps the bit. -/
@[simp] theorem FixedPortPairing.edgeParityState_apply
    (flag : Fin code.flag_count) (bit : Bool) :
    pairing.edgeParityState (flag, bit) =
      (code.pairing flag, bit) := rfl

/-- The mate parity step sends a port flag to the flag of its mate and flips the bit. -/
@[simp] theorem FixedPortPairing.mateParityState_portFlag
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) (bit : Bool) :
    pairing.mateParityState hwell
        (code.portFlag vertex port, bit) =
      (code.portFlag vertex (pairing.mate vertex port), !bit) := by
  simp [FixedPortPairing.mateParityState,
    hwell.attach_portFlag,
    pairing.effectiveMateFlag_portFlag]

/-- The mate parity step fixes boundary flags. -/
@[simp] theorem FixedPortPairing.mateParityState_boundaryFlag
    (boundary : Fin code.boundaryCount) (bit : Bool) :
    pairing.mateParityState hwell
        (code.boundaryFlag boundary, bit) =
      (code.boundaryFlag boundary, bit) := by
  simp [FixedPortPairing.mateParityState,
    hwell.attach_boundaryFlag,
    pairing.effectiveMateFlag_boundaryFlag]

/-- A finite numeric encoding of a flag and one parity bit. -/
def curveParityFlagEquiv (code : ShapeCode) :
    (Fin code.flag_count × Bool) ≃ Fin (code.flag_count * 2) :=
  ((Equiv.refl (Fin code.flag_count)).prodCongr
    finTwoEquiv.symm).trans finProdFinEquiv

/-- The numeric two-transition map for parity-labelled curve walks.
`rotation` is the local mate move; `pairing` is the physical edge. -/
def FixedPortPairing.curveParityReachCode : MapCode where
  dartCount := code.flag_count * 2
  rotation := fun encoded =>
    curveParityFlagEquiv code
      (pairing.mateParityState hwell
        ((curveParityFlagEquiv code).symm encoded))
  pairing := fun encoded =>
    curveParityFlagEquiv code
      (pairing.edgeParityState
        ((curveParityFlagEquiv code).symm encoded))

/-- The rotation of the parity cover code acts on a flag state by the mate parity state map. -/
@[simp] theorem FixedPortPairing.curveParityReachCode_rotation
    (state : Fin code.flag_count × Bool) :
    (pairing.curveParityReachCode hwell).rotation
        (curveParityFlagEquiv code state) =
      curveParityFlagEquiv code
        (pairing.mateParityState hwell state) := by
  simp [FixedPortPairing.curveParityReachCode]

/-- The pairing of the parity cover code acts on a flag state by the edge parity state map. -/
@[simp] theorem FixedPortPairing.curveParityReachCode_pairing
    (state : Fin code.flag_count × Bool) :
    (pairing.curveParityReachCode hwell).pairing
        (curveParityFlagEquiv code state) =
      curveParityFlagEquiv code
        (pairing.edgeParityState state) := by
  simp [FixedPortPairing.curveParityReachCode]

end SymPlGH.Source
