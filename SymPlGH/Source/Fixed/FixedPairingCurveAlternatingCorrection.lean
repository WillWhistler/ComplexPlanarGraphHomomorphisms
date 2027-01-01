module

public import SymPlGH.Source.FinitePairing
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.ZMod.Basic
public import SymPlGH.Source.Fixed.FixedPairingCurveClosedBoundarySide

/-!
# The alternating correction on actual shape flags

The physical edge pairing is free. The local matched-port pairing is
free on attached flags and fixes outer boundary flags. The finite
two-matching colouring theorem supplies a bit that toggles across both
relations. Restricting it to one complete curve component supplies the
exact correction needed by the planar side construction.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Source.MarkedCurve
open scoped Classical

/-- The local matching extended to all actual flags by fixing outer
boundary flags. -/
noncomputable def FixedPortPairing.mateFlag
    {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code)
    (flag : Fin code.flag_count) : Fin code.flag_count :=
  match h : code.attach flag with
  | .inl vertex =>
      code.portFlag vertex
        (pairing.mate vertex
          (code.portOfFlag hwell vertex flag h))
  | .inr _ => flag

/-- The mate flag of a port flag is the flag of the paired port. -/
@[simp] theorem FixedPortPairing.mateFlag_portFlag
    {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    pairing.mateFlag hwell (code.portFlag vertex port) =
      code.portFlag vertex (pairing.mate vertex port) := by
  unfold FixedPortPairing.mateFlag
  split
  · rename_i other heq
    rw [hwell.attach_portFlag] at heq
    cases heq
    simp only [code.portOfFlag_portFlag]
  · rename_i other heq
    rw [hwell.attach_portFlag] at heq
    cases heq

/-- A boundary flag is its own mate. -/
@[simp] theorem FixedPortPairing.mateFlag_boundaryFlag
    {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code)
    (boundary : Fin code.boundaryCount) :
    pairing.mateFlag hwell (code.boundaryFlag boundary) =
      code.boundaryFlag boundary := by
  unfold FixedPortPairing.mateFlag
  split
  · rename_i other heq
    rw [hwell.attach_boundaryFlag] at heq
    cases heq
  · rfl

/-- The mate flag map is an involution. -/
theorem FixedPortPairing.mateFlag_involutive
    {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code) :
    Function.Involutive (pairing.mateFlag hwell) := by
  intro flag
  cases hattach : code.attach flag with
  | inl vertex =>
      let port := code.portOfFlag hwell vertex flag hattach
      have hflag : code.portFlag vertex port = flag :=
        code.portFlag_portOfFlag hwell vertex flag hattach
      rw [← hflag]
      simp [pairing.mate_involutive]
  | inr boundary =>
      have hfixed : pairing.mateFlag hwell flag = flag := by
        unfold FixedPortPairing.mateFlag
        split <;> simp_all
      simp [hfixed]

/-- No port flag is its own mate. -/
theorem FixedPortPairing.mateFlag_portFlag_ne
    {code : ShapeCode} (hwell : code.WellFormed)
    (pairing : FixedPortPairing code)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    pairing.mateFlag hwell (code.portFlag vertex port) ≠
      code.portFlag vertex port := by
  rw [pairing.mateFlag_portFlag hwell]
  intro h
  exact pairing.mate_fixedPointFree vertex port
    (hwell.portFlag_injective vertex h)

end SymPlGH.Source
