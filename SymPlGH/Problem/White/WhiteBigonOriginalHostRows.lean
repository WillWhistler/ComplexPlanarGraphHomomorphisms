module

public import SymPlGH.Problem.Checkerboard.CheckerboardLiveCornerAngles
public import SymPlGH.Problem.Measured.MeasuredCornerGap
public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry
public import SymPlGH.Problem.DartArcGerms
public import SymPlGH.Problem.RadialSectors
public import PlanarHom.PlaneDiskSquareMap
public import PlanarHom.PlanarNeighborhoods
public import SymPlGH.Problem.Selected.SelectedOccurrencePaths
public import PlanarHom.PlanarityLRRealizationGermPieces
public import Mathlib.Topology.Order.DenselyOrdered
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Problem.OrientedCycleDisk
public import SymPlGH.Source.Checkerboard.CheckerboardLiveTrackConnected
public import SymPlGH.Problem.Checkerboard.CheckerboardBlackCornerBoundary
public import SymPlGH.Problem.White.WhiteBigonNumberedGateRim
public import SymPlGH.Source.Checkerboard.CheckerboardBigonDeletion
public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoRootContour
public import SymPlGH.Source.Map.MapForwardOrbitTour
public import SymPlGH.Source.Map.MapOrbitPortListSuccessor
public import PlanarHom.CyclicRowCutUniqueness

/-!
# Read the whole original black host around its white-bigon gap

The host word starts immediately after the removed black flag
in inverse face order. Each consecutive pair of its actual
marked occurrences has a placed directed route in the original
host tree together with its two old terminal spokes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation Set PlanarHom MultiGraph Kasteleyn
open SymPlGH.Bridge.RotationWheel

variable {n : ℕ} {S : PermutationSystem (Fin n)}

private theorem formPerm_orbit_apply (p : Perm (Fin n)) (seed a : Fin n)
    (on : a ∈ orbitPortList p seed) : (orbitPortList p seed).formPerm a = p a := by
  have next := orbitPortList_next_eq_rotation p seed a on
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp on
  rw [List.formPerm_apply_getElem _ (orbitPortList_nodup _ _) i hi]
  rw [List.next_getElem _ (orbitPortList_nodup _ _) i hi] at next
  exact next

/-- The forward and backward tours based at the same flag are
printed with the same first flag and the opposite remaining order. -/
theorem orbitPortList_symm_eq_reverseTail (p : Perm (Fin n)) (seed : Fin n) :
    orbitPortList p.symm seed = seed :: ((orbitPortList p seed).drop 1).reverse := by
  let f := orbitPortList p seed
  let r := orbitPortList p.symm seed
  have split (q : Perm (Fin n)) : seed :: (orbitPortList q seed).drop 1 = orbitPortList q seed := by
    have positive := orbitPortList_nonempty q seed
    simpa only [List.drop_one,orbitPortList_head] using List.cons_head_tail (List.ne_nil_of_length_pos positive)
  have forward : f.reverse = (f.drop 1).reverse ++ [seed] := by
    simpa only [List.reverse_cons] using congrArg List.reverse (split p).symm
  have backward : r ~r (r.drop 1 ++ [seed]) := by
    have rotate : ([seed] ++ r.drop 1) ~r (r.drop 1 ++ [seed]) := List.isRotated_append
    have reads : seed :: r.drop 1 = r := split p.symm
    exact Eq.mp (congrArg (fun lhs => lhs ~r (r.drop 1 ++ [seed])) reads) rotate
  have fNames (a : Fin n) : a ∈ f ↔ a ∈ r := by
    simp only [f,r,mem_orbitPortList_iff_sameCycle]
    exact sameCycle_inv.symm
  have samePerm : f.reverse.formPerm = r.formPerm := by
    apply Equiv.ext
    intro a
    rw [List.formPerm_reverse,Equiv.Perm.inv_def]
    by_cases seen : a ∈ r
    · rw [formPerm_orbit_apply _ _ _ seen]
      apply (f.formPerm.symm_apply_eq).mpr
      have before : p.symm a ∈ f := by
        rw [mem_orbitPortList_iff_sameCycle]
        have inOrbit : p.SameCycle seed a := (mem_orbitPortList_iff_sameCycle _ _ _).mp ((fNames a).mpr seen)
        have after : p.SameCycle (p.symm a) a := ⟨1,by rw [zpow_one]; exact p.apply_symm_apply a⟩
        exact inOrbit.trans after.symm
      rw [formPerm_orbit_apply _ _ _ before,p.apply_symm_apply]
    · have off : a ∉ f := fun h => seen ((fNames a).mp h)
      rw [List.formPerm_apply_of_notMem seen]
      exact (f.formPerm.symm_apply_eq).mpr (List.formPerm_apply_of_notMem off).symm
  have fNodup : f.reverse.Nodup := List.nodup_reverse.mpr (orbitPortList_nodup p seed)
  have rNodup : r.Nodup := orbitPortList_nodup p.symm seed
  have sameRows : (f.drop 1).reverse ++ [seed] = r.drop 1 ++ [seed] := ending_words_eq (f.drop 1).reverse (r.drop 1) seed (forward ▸ fNodup)
    (backward.nodup_iff.mp rNodup) (fun a => by
      rw [← forward,List.mem_reverse]
      exact (fNames a).trans backward.mem_iff)
    ((congrArg List.formPerm forward).symm.trans (samePerm.trans (List.formPerm_eq_of_isRotated rNodup backward)))
  have tails := List.append_cancel_right sameRows
  change r = seed :: (f.drop 1).reverse
  rw [tails]
  exact (split p.symm).symm

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
  {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

end SymPlGH.Source.MapCode
