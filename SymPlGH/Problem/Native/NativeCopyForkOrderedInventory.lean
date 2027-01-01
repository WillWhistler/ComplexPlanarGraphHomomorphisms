module

public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyJoinOrder
public import SymPlGH.Problem.NativeMeasured.NativeMeasuredCopyFork

/-!
# The intrinsic ordered return of the actual three-tile COPY fork
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory

open PlanarHom MultiGraph PlaneOrientation Kasteleyn Set
open Equiv Equiv.Perm SymPlGH.Source.Permutation
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {side : Bool}
  {S W : Type} {Port : S → Type} {A : NativeSeamPlacement R Port W} [Finite W]

local notation "Flag" => nativeSocketDart (W := W)
local notation "Owner" => fun (p : W × Bool) => (A.ends.symm p).1
local notation "Host" => fun (d : Dart W) => (A.tileConnectorGraph.dartPair d).1
local notation "Orient" => fun (positive : Bool) (row : List (Dart W)) => if positive then row else row.reverse
local notation "Empty" => (∅ : Set W)

variable {firstWord lastWord : Fin 2 → Bool} {copyWord : Fin 3 → Bool}
  {firstGadget : ResidueBoundaryGadget R firstWord} {lastGadget : ResidueBoundaryGadget R lastWord}
  {copyGadget : ResidueBoundaryGadget R copyWord}
  (lead : A.LocatedFactor firstGadget) (trail : A.LocatedFactor lastGadget) (copy : A.LocatedFactor copyGadget)
  (leading : A.MeasuredCopyTile side lead.site) (trailing : A.MeasuredCopyTile side trail.site)
  (branching : A.MeasuredCopyTile side copy.site)

local notation "Inlet" => lead.atPin (0 : Fin 2)
local notation "FirstJoin" => lead.atPin (1 : Fin 2)
local notation "Begin" => copy.atPin (0 : Fin 3)
local notation "Arm" => copy.atPin (1 : Fin 3)
local notation "SecondJoin" => copy.atPin (2 : Fin 3)
local notation "End" => trail.atPin (0 : Fin 2)
local notation "Continue" => trail.atPin (1 : Fin 2)

end SymPlGH.TwoSorted.NativeSeamPlacement.MeasuredCopyInventory
