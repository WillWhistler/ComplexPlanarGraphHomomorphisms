module

public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryColumn
public import SymPlGH.Bridge.Rational.RationalSelectedRowLabelSwap
public import SymPlGH.Complexity.Structured.RationalSelectedRowTranscriptStep

/-!
# Selected original rows printed by one successful pivot

The physical row transcript stores current source-row labels and the
selected original rows. This theorem compares its one successful step
with the selected-minor history. The columns belong to a separate
physical transcript; the pivot row list here is printed by a costed
program rather than reconstructed from proof data.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured


private theorem selectedRows_ofFn_append
    {rank m : ℕ}
    (selected : Fin rank → Fin m) (row : Fin m) :
    List.ofFn (fun i : Fin (rank + 1) =>
      (rationalSelectOne selected row i).val) =
      List.ofFn (fun i : Fin rank => (selected i).val) ++
        [row.val] := by
  have hfun :
      (fun i : Fin (rank + 1) =>
        (rationalSelectOne selected row i).val) =
        Fin.append
          (fun i : Fin rank => (selected i).val)
          (fun _ : Fin 1 => row.val) := by
    funext i
    rw [rationalSelectOne_eq_append]
    refine Fin.addCases (fun earlier => ?_) (fun last => ?_) i
    · simp
    · fin_cases last
      simp
  rw [hfun, List.ofFn_fin_append]
  simp

end SymPlGH.Bridge
