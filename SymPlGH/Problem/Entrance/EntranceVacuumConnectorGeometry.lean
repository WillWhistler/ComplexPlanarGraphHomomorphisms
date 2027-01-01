module

public import SymPlGH.Problem.Entrance.EntranceVacuumCollarPlacement

/-!
# Draw the actual four vacuum connector arcs

The owner remains at the original input slots. The paid sources
occupy the outer halves of their existing clear collars. Their two
retained sockets join the owner by the inner radial halves.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval
open SymPlGH.OrderedPortDrawing

def middleRadius (radius : ℝ) := (1+radius)/2

/-- The radial connector runs from the marked vacuum output
back to the original completed owner's input. -/
def completedVacuumConnector (H : Plane ≃ₜ Plane) (base : Circle) {lo hi : unitInterval}
    (gap : lo < hi) (radius : ℝ) (bank : Bool) (i : Fin 2) : C(unitInterval,Plane) :=
  (homeomorphicDiskCollarArc H (middleRadius radius)
    (roundRimTraversal H base (completedInputTime gap (completedVacuumSlot bank i)))).comp
      ⟨unitInterval.symm,unitInterval.continuous_symm⟩

variable (H : Plane ≃ₜ Plane) (base : Circle) {lo hi : unitInterval} (gap : lo < hi)
variable (radius : ℝ)

/-- The target is the same original numbered input location. -/
theorem completedVacuumConnector_one (bank : Bool) (i : Fin 2) :
    completedVacuumConnector H base gap radius bank i 1 =
      roundRimTraversal H base (completedInputTime gap (completedVacuumSlot bank i)) := by
  change homeomorphicDiskCollarArc H (middleRadius radius) _ (unitInterval.symm 1) = _
  rw [unitInterval.symm_one,homeomorphicDiskCollarArc_zero]

private theorem on_rim_sphere (t : unitInterval) : roundRimTraversal H base t ∈ H '' Metric.sphere (0 : Plane) 1 := by
  rw [← homeomorphicClosedDisk_frontier_eq]
  exact roundRimTraversal_on_frontier H base t

private theorem vacuumSlot_injective : Function.Injective (fun p : Bool × Fin 2 => completedVacuumSlot p.1 p.2) := by
  decide

/-- Two input arcs only meet when both their original socket
and their directed parameter are identical. -/
theorem completedVacuumConnector_injective (wide : 1 < radius) {bank other : Bool} {i j : Fin 2}
    {s t : unitInterval}
    (same : completedVacuumConnector H base gap radius bank i s =
        completedVacuumConnector H base gap radius other j t) :
    (bank,i) = (other,j) ∧ s = t := by
  let u := completedInputTime gap (completedVacuumSlot bank i)
  let v := completedInputTime gap (completedVacuumSlot other j)
  have live : 1 < middleRadius radius := by dsimp only [middleRadius]; linarith
  change homeomorphicDiskCollarArc H (middleRadius radius) (roundRimTraversal H base u) (unitInterval.symm s) =
    homeomorphicDiskCollarArc H (middleRadius radius) (roundRimTraversal H base v) (unitInterval.symm t) at same
  obtain ⟨point,depth⟩ := homeomorphicDiskCollarArc_injective H live (on_rim_sphere H base u) (on_rim_sphere H base v) same
  have first : u < 1 := (completedInputTime_mem gap (completedVacuumSlot bank i)).2.trans_le hi.prop.2
  have second : v < 1 := (completedInputTime_mem gap (completedVacuumSlot other j)).2.trans_le hi.prop.2
  have times : u = v := roundRimTraversal_injOn_before_end H base first second point
  have slots : completedVacuumSlot bank i = completedVacuumSlot other j :=
    (show StrictMono (completedInputTime gap) from fun _ _ before =>
      SharedGap.socketHeight_strictMono _ _ gap before).injective times
  exact ⟨vacuumSlot_injective slots,unitInterval.symm_involutive.injective depth⟩

variable {V E : Type} {G : MultiGraph V E} {ports : Fin 2 ↪ V}

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
