module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellsMemOf
public import SymPlGH.Evaluation.Odd.Record.Bent.BentRootClassLand
public import SymPlGH.Evaluation.Odd.Record.Bent.BentRootTransportsOf
public import SymPlGH.Evaluation.Odd.Record.Bent.BentRootClassTypesOf
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCentreSelectorLeftHJMemOf
public import SymPlGH.Evaluation.Odd.Record.Bent.BentCentreSelectorRightHJMemOf
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentLandRight
public import SymPlGH.Util.KernelRefl

/-!
# The cell premises with the member laws at every record frame

Lemmas 15.17, 15.19 and 15.24.

The class corner laws at the classes of the slot translates of the root (`rnatBentClassLawsRoot_of_rootClass`) are the
class laws (`rnatBentClassLaws_of_root`). With the slot parts and the types of the pieces of a whole root class, both
from the right landing, and the selectors of the centre at the members they give the cell premises with the member laws
at every record frame from the right landing (`rnatBentCellsMem_of_landRight`), and so unconditionally
(`rnatBentCellsMem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

/-- **The class laws from the class corner laws at the classes of the slot translates of the root**
(Lemmas 15.17 and 15.24): the two statements have the same body. -/
theorem rnatBentClassLaws_of_root (h : RNatBentClassLawsRoot) : RNatBentClassLaws := by
  kernel_exact @h

/-- **The class laws from the slot parts and the types of the pieces of the root classes** (Lemmas 15.17 and 15.24). -/
theorem rnatBentClassLaws_of_rootClass (hS : RNatBentRootSlotParts) (hP : RNatBentRootClassTypes) :
    RNatBentClassLaws := by
  have h : RNatBentClassLawsRoot := @rnatBentClassLawsRoot_of_rootClass @hS @hP
  exact @rnatBentClassLaws_of_root @h

/-- **The cell premises with the member laws at every record frame from the slot parts, the types of the pieces of
the root classes and the selectors of the centre at the members** (Lemmas 15.17, 15.19 and 15.24). -/
theorem rnatBentCellsMem_of_rootClass (hS : RNatBentRootSlotParts) (hP : RNatBentRootClassTypes)
    (hSL : RNatBentCentreSelectorLeftHJMem) (hSR : RNatBentCentreSelectorRightHJMem) : RNatBentCellsMem := by
  have hcls : RNatBentClassLaws := @rnatBentClassLaws_of_rootClass @hS @hP
  exact @rnatBentCellsMem_of @hcls @hSL @hSR

/-- **The cell premises with the member laws at every record frame from the right landing**
(Lemmas 15.17, 15.19 and 15.24): the slot parts from the part readings of the classes
(`rnatBentRootSlotParts_of`) and the types of the pieces of a whole root class (`rnatBentRootClassTypes_of_landRight`),
both from the right landing. -/
theorem rnatBentCellsMem_of_landRight (hr : RNatBentLandOutputRight) : RNatBentCellsMem := by
  have hPR : RNatBentPartReadsClass := @rnatBentPartReadsClass_of_landRight @hr
  have hS : RNatBentRootSlotParts := @rnatBentRootSlotParts_of @hPR
  have hP : RNatBentRootClassTypes := @rnatBentRootClassTypes_of_landRight @hr
  exact @rnatBentCellsMem_of_rootClass @hS @hP @rnatBentCentreSelectorLeftHJMem
    @rnatBentCentreSelectorRightHJMem

/-- **The cell premises with the member laws at every record frame** (Lemmas 15.17, 15.19 and 15.24). -/
theorem rnatBentCellsMem : RNatBentCellsMem :=
  @rnatBentCellsMem_of_landRight @rnatBentLandOutputRight

end SymPlGH.Evaluation.Odd.Record
