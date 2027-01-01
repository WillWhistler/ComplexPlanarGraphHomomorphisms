module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentC2HostCut
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableCentreK
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStepOneVacK

public import SymPlGH.Util.KernelRefl
/-!
# The cut of the lists of codes at every cell (Section 15)

See Section 15.

* `rnatBentCentreCables`: **the host comparison of the code of the centre at every cell** (`centreHostCable_of_E` at
  `stepOne_vac_K`);
* `rnatBentCopyCutsHL`: **the cut of the lists of codes at every cell**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

set_option maxHeartbeats 350000 in
/-- **The host comparison of the code of the centre at every cell** (Lemma 15.17). -/
theorem rnatBentCentreCables : RNatBentCentreCables := by
  refine ⟨?_⟩
  intro q P Rp D s C hs finite roots pair inR inL S Y Hz
  kernel_exact Y.centreHostCable_of_E Hz (by
    kernel_exact fun (x : Bool) (d : PositionPair S.outer Y.O) => Y.stepOne_vac_K d x Hz)

/-- **The cut of the lists of codes at every cell** (Section 15). -/
theorem rnatBentCopyCutsHL : RNatBentCopyCutsHL :=
  rnatBentCopyCutsHL_of_centre rnatBentCentreCables

end SymPlGH.Evaluation.Odd.Record
