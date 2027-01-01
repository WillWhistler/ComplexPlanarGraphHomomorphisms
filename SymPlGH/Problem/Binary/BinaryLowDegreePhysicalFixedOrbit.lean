module

public import SymPlGH.Problem.Binary.BinaryMixedHolantCaseOnePhysicalValueProgram
public import SymPlGH.Problem.Binary.BinaryMixedChartPortEquiv
public import SymPlGH.Source.TwoMatchingClosedOrbit
public import SymPlGH.Source.TwoMatchingConnectedEndpoints
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import SymPlGH.Algorithm.Pfaffian.FiniteFaceIdentifiers
public import SymPlGH.Problem.Binary.BinaryLowDegreePhysicalComponentSeeds
public import SymPlGH.Problem.Binary.BinaryMixedHolantCaseOneLocalNormalForm
/-!
# The paid tour of a fixed physical successor point

A loop at a degree-two vertex can make the alternating successor fix
one physical half-edge. Mathlib's permutation cycle list omits fixed
points, while the paid numeric scanner correctly emits that port
once. This handles the one-matrix closed component separately from
the moved-orbit theorem.
-/

@[expose] public section

namespace SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian

/-- The paid numeric scanner emits one fixed permutation point once,
even though `Equiv.Perm.toList` is empty there. -/
theorem numericOrbitTourProgram_fixedPoint
    {count : ℕ} (step : Equiv.Perm (Fin count))
    (start : Fin count) (hfixed : step start = start) :
    numericOrbitTourProgram.run
      (numericSuccessorTable step, start.val) = [start.val] := by
  rw [numericOrbitTourProgram_run]
  unfold numericOrbitTour
  rw [numericOrbitTourVisits_permutation]
  have hiter (n : ℕ) :
      List.iterate step start n = List.replicate n start := by
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [List.iterate, hfixed, ih, List.replicate_succ]
  rw [hiter]
  cases count with
  | zero => exact False.elim (Nat.not_lt_zero _ start.isLt)
  | succ n =>
      simp only [List.replicate_succ, List.map_cons,
        List.map_replicate]
      change numericFirstOccurrences
        ([start.val] ++ List.replicate n start.val) = [start.val]
      exact numericFirstOccurrences_append_eq_prefix
        [start.val] (List.replicate n start.val)
        (by simp) (by simp)

end SymPlGH.Source

namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian

end SymPlGH.GHStatement
