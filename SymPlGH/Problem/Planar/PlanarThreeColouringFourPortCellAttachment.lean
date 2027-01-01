module

public import SymPlGH.Problem.Planar.PlanarPottsFacePortJoinTrace
public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumJoinAtFacePorts
public import Mathlib.Tactic

/-!
# Four-port physical cell attachment

The first face-port join attaches a standalone planar cell to a planar
host. Three further certified same-face joins identify the remaining
terminal pairs. The construction records the exact terminal meaning of
those later joins; the local cell's colouring fibre is a separate input.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open scoped Classical

/-- One actual cross-component bridge and three actual within-component
face-port joins. The port law states exactly which host/cell terminals
the three trace instructions identify. -/
structure FourPortCellAttachment (host cell : PlanarPottsInput) where
  hostPort : Fin 4 → Fin host.val.dartCount
  cellPort : Fin 4 → Fin cell.val.dartCount
  trace : FacePortJoinTrace 3 (host.val.dartCount + cell.val.dartCount)
  start : trace.stage 0 =
    joinDisjointPlanarPottsInputAtFacePorts host cell
      (hostPort 0) (cellPort 0)
  remainingPort : ∀ colour : Fin (host.val.dartCount + cell.val.dartCount) → Fin 3,
    (∀ index (hindex : index < 3),
      trace.PortEquality index hindex colour) ↔
      let pair := disjointSumColourEquiv host.val cell.val (Fin 3) colour
      ∀ index : Fin 3,
        pair.1 (hostPort index.succ) = pair.2 (cellPort index.succ)

namespace FourPortCellAttachment

/-- The map after attaching the cell at all four ports. -/
def finalInput {host cell : PlanarPottsInput}
    (data : FourPortCellAttachment host cell) : PlanarPottsInput :=
  data.trace.stage 3

end FourPortCellAttachment

/-- The exact terminal relation of an unmarked or marked weak
crossover. The marked version also requires the original source edge
between the two input signals to be properly coloured. -/
def CrossingBoundaryAccepted
    (marked : Bool) (boundary : Fin 4 → Fin 3) : Prop :=
  boundary 0 = boundary 2 ∧
    boundary 1 = boundary 3 ∧
      (marked = true → boundary 0 ≠ boundary 1)

/-- A physical list of certified cell attachments with the local 2/0
Hunt boundary law. No assumption is made that all old proper host
colourings satisfy the next cell's crossing or marked-edge condition. -/
structure FourPortFilteredCellSchedule
    (requests : List ((ℕ × ℕ) × Bool)) where
  stage : ℕ → PlanarPottsInput
  cell : Fin requests.length → PlanarPottsInput
  attachment : ∀ index : Fin requests.length,
    FourPortCellAttachment (stage index.val) (cell index)
  next : ∀ index : Fin requests.length,
    (attachment index).finalInput = stage (index.val + 1)
  localFibre : ∀ (index : Fin requests.length)
      (boundary : Fin 4 → Fin 3),
    Nat.card {cellColour : Fin (cell index).val.dartCount → Fin 3 //
      ProperThreeColouring (cell index).val cellColour ∧
        ∀ port : Fin 4,
          cellColour ((attachment index).cellPort port) = boundary port} =
      if CrossingBoundaryAccepted requests[index].2 boundary then 2 else 0

namespace FourPortFilteredCellSchedule

end FourPortFilteredCellSchedule

/-- One scheduled physical cell per lower-triangular request. The
attachment supplies the actual planar first join and three face joins;
`localFibre` is precisely the remaining 2/0 theorem for the supplied
unmarked or marked cell; `hostAccepted` records the crossing and marked
edge conditions on every old proper host colouring. -/
structure FourPortCellSchedule
    (requests : List ((ℕ × ℕ) × Bool)) where
  stage : ℕ → PlanarPottsInput
  cell : Fin requests.length → PlanarPottsInput
  attachment : ∀ index : Fin requests.length,
    FourPortCellAttachment (stage index.val) (cell index)
  next : ∀ index : Fin requests.length,
    (attachment index).finalInput = stage (index.val + 1)
  localFibre : ∀ (index : Fin requests.length)
      (boundary : Fin 4 → Fin 3),
    Nat.card {cellColour : Fin (cell index).val.dartCount → Fin 3 //
      ProperThreeColouring (cell index).val cellColour ∧
        ∀ port : Fin 4,
          cellColour ((attachment index).cellPort port) = boundary port} =
      if CrossingBoundaryAccepted requests[index].2 boundary then 2 else 0
  hostAccepted : ∀ (index : Fin requests.length)
      (hostColour : Fin (stage index.val).val.dartCount → Fin 3),
    ProperThreeColouring (stage index.val).val hostColour →
      CrossingBoundaryAccepted requests[index].2
        (fun port => hostColour ((attachment index).hostPort port))

namespace FourPortCellSchedule

end FourPortCellSchedule

end SymPlGH.Problem
