module

public import SymPlGH.Source.Fixed.FixedPairingCurveAlternatingCorrection
public import SymPlGH.Source.Fixed.FixedPairingCurveConnectedEnds
public import SymPlGH.Source.Fixed.FixedPairingCurveQuotient
public import SymPlGH.Source.Map.MapComponentReachability
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Effective reachability of a physical fixed-pairing curve

Every attached flag has a unique ordered port. `Fin.find` recovers it
by a bounded search of that vertex's port table. The resulting local
mate map is executable and agrees with the choice-based map.
Using it as one transition of `MapCode.reachableFrom` makes complete
curve connectivity decidable by a bounded finite closure. This file
proves the semantic bridge, without a TM2 bit-cost claim.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Source.MarkedCurve

end SymPlGH.Source

namespace SymPlGH.Diagram.ShapeCode

/-- Search the finite port table for the unique port occupying an
attached flag. -/
def effectivePortOfFlag
    (code : ShapeCode) (hwell : code.WellFormed)
    (vertex : Fin code.vertexCount)
    (flag : Fin code.flag_count)
    (hattach : code.attach flag = Sum.inl vertex) :
    Fin (code.arity vertex) :=
  Fin.find (fun port => code.portFlag vertex port = flag)
    (hwell.portFlag_complete vertex flag hattach)

/-- The port flag of the effective port of a flag attached to a vertex is that flag. -/
theorem portFlag_effectivePortOfFlag
    (code : ShapeCode) (hwell : code.WellFormed)
    (vertex : Fin code.vertexCount)
    (flag : Fin code.flag_count)
    (hattach : code.attach flag = Sum.inl vertex) :
    code.portFlag vertex
        (code.effectivePortOfFlag hwell vertex flag hattach) =
      flag :=
  Fin.find_spec (hwell.portFlag_complete vertex flag hattach)

/-- The bounded search returns the same unique port as the older
choice-based proof-side definition. -/
theorem effectivePortOfFlag_eq_portOfFlag
    (code : ShapeCode) (hwell : code.WellFormed)
    (vertex : Fin code.vertexCount)
    (flag : Fin code.flag_count)
    (hattach : code.attach flag = Sum.inl vertex) :
    code.effectivePortOfFlag hwell vertex flag hattach =
      code.portOfFlag hwell vertex flag hattach := by
  apply hwell.portFlag_injective vertex
  rw [code.portFlag_effectivePortOfFlag hwell,
    code.portFlag_portOfFlag hwell]

end SymPlGH.Diagram.ShapeCode

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Source.MarkedCurve

/-- A fully finite-table implementation of the partial local mate
involution. A boundary flag is fixed. -/
def FixedPortPairing.effectiveMateFlag
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (hwell : code.WellFormed)
    (flag : Fin code.flag_count) : Fin code.flag_count :=
  match h : code.attach flag with
  | .inl vertex =>
      code.portFlag vertex
        (pairing.mate vertex
          (code.effectivePortOfFlag hwell vertex flag h))
  | .inr _ => flag

/-- The effective mate flag is the mate flag. -/
theorem FixedPortPairing.effectiveMateFlag_eq_mateFlag
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (hwell : code.WellFormed)
    (flag : Fin code.flag_count) :
    pairing.effectiveMateFlag hwell flag =
      pairing.mateFlag hwell flag := by
  unfold FixedPortPairing.effectiveMateFlag
    FixedPortPairing.mateFlag
  simp only [code.effectivePortOfFlag_eq_portOfFlag]
  rfl

/-- The effective mate of a port flag is the flag of the paired port. -/
@[simp] theorem FixedPortPairing.effectiveMateFlag_portFlag
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (hwell : code.WellFormed)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    pairing.effectiveMateFlag hwell
        (code.portFlag vertex port) =
      code.portFlag vertex (pairing.mate vertex port) := by
  rw [pairing.effectiveMateFlag_eq_mateFlag,
    pairing.mateFlag_portFlag]

/-- The effective mate of a boundary flag is itself. -/
@[simp] theorem FixedPortPairing.effectiveMateFlag_boundaryFlag
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (hwell : code.WellFormed)
    (boundary : Fin code.boundaryCount) :
    pairing.effectiveMateFlag hwell
        (code.boundaryFlag boundary) =
      code.boundaryFlag boundary := by
  rw [pairing.effectiveMateFlag_eq_mateFlag,
    pairing.mateFlag_boundaryFlag]

/-- The bounded two-transition closure with the
physical edge and executable local mate tables. This `MapCode` is
used for connectivity; its local mate may fix boundary flags. -/
def FixedPortPairing.curveReachCode
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (hwell : code.WellFormed) : MapCode where
  dartCount := code.flag_count
  rotation := pairing.effectiveMateFlag hwell
  pairing := code.pairing

/-- One physical curve move is a step of the finite closure. -/
theorem FixedPortPairing.curveMove_componentStep
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (hwell : code.WellFormed)
    {first last : Fin code.flag_count}
    (move : CurveMove pairing first last) :
    (pairing.curveReachCode hwell).ComponentStep first last := by
  cases move with
  | edge flag =>
      exact Or.inr rfl
  | through vertex port =>
      exact Or.inl
        (pairing.effectiveMateFlag_portFlag hwell vertex port)

/-- Conversely, a finite-closure transition is either a real
physical move or a trivial fixed boundary-mate step. -/
theorem FixedPortPairing.componentStep_curveConnected
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (hwell : code.WellFormed)
    {first last : Fin code.flag_count}
    (step : (pairing.curveReachCode hwell).ComponentStep
      first last) :
    CurveConnected pairing first last := by
  rcases step with hmate | hedge
  · change pairing.effectiveMateFlag hwell first = last at hmate
    cases hattach : code.attach first with
    | inl vertex =>
        let port := code.effectivePortOfFlag hwell vertex first hattach
        have hflag : code.portFlag vertex port = first :=
          code.portFlag_effectivePortOfFlag hwell vertex first hattach
        have hlast : code.portFlag vertex
            (pairing.mate vertex port) = last := by
          have hvalue := pairing.effectiveMateFlag_portFlag
            hwell vertex port
          rw [hflag] at hvalue
          exact hvalue.symm.trans hmate
        rw [← hflag, ← hlast]
        exact ⟨Walk.cons (CurveMove.through vertex port)
          (Walk.refl _)⟩
    | inr boundary =>
        have hlast : first = last := by
          have hflag : first = code.boundaryFlag boundary :=
            hwell.boundaryFlag_complete boundary first hattach
          have hfixed : pairing.effectiveMateFlag hwell first = first := by
            rw [hflag]
            exact pairing.effectiveMateFlag_boundaryFlag hwell boundary
          exact hfixed.symm.trans hmate
        exact Eq.mp
          (congrArg (CurveConnected pairing first) hlast)
          (curveConnected_refl pairing first)
  · change code.pairing first = last at hedge
    subst last
    exact ⟨Walk.cons (CurveMove.edge first) (Walk.refl _)⟩

/-- The bounded closure's edge relation and physical curve walks
have the same reflexive-transitive reachability. -/
theorem FixedPortPairing.curveConnected_iff_reflTransGen
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (hwell : code.WellFormed)
    (first last : Fin code.flag_count) :
    CurveConnected pairing first last ↔
      Relation.ReflTransGen
        (pairing.curveReachCode hwell).ComponentStep
        first last := by
  constructor
  · rintro ⟨walk⟩
    induction walk with
    | refl => exact Relation.ReflTransGen.refl
    | @cons first middle last move remaining ih =>
        exact Relation.ReflTransGen.head
          (pairing.curveMove_componentStep hwell move) ih
  · intro hwalk
    induction hwalk with
    | refl => exact curveConnected_refl pairing first
    | @tail middle last _ step ih =>
        exact curveConnected_trans pairing ih
          (pairing.componentStep_curveConnected hwell step)

/-- Complete-curve connectivity is decided by a bounded closure of
the numeric edge and local-mate tables. -/
theorem FixedPortPairing.mem_curveReachCode_reachableFrom_iff
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (hwell : code.WellFormed)
    (first last : Fin code.flag_count) :
    last ∈ (pairing.curveReachCode hwell).reachableFrom first ↔
      CurveConnected pairing first last := by
  exact ((pairing.curveReachCode hwell).mem_reachableFrom_iff_reflTransGen
    first last).trans
      (pairing.curveConnected_iff_reflTransGen hwell first last).symm

/-- The executable reached set, explicitly typed on the source shape's
flag carrier. -/
def FixedPortPairing.reachableCurveFlags
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (hwell : code.WellFormed)
    (first : Fin code.flag_count) : Finset (Fin code.flag_count) :=
  (pairing.curveReachCode hwell).reachableFrom first

/-- A flag is among the reachable curve flags exactly when it is curve connected to the start. -/
theorem FixedPortPairing.mem_reachableCurveFlags_iff
    {code : ShapeCode} (pairing : FixedPortPairing code)
    (hwell : code.WellFormed)
    (first last : Fin code.flag_count) :
    last ∈ pairing.reachableCurveFlags hwell first ↔
      CurveConnected pairing first last :=
  pairing.mem_curveReachCode_reachableFrom_iff hwell first last

end SymPlGH.Source
