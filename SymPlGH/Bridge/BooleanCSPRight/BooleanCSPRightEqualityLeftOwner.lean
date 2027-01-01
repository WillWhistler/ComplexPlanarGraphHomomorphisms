module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySurvivorArity

/-!
# Owner of each surviving left incidence edge

The first fused variable row owns edges from either original variable.
The removed variable is retained as an empty numeric row. Every other
row, and every row in the self-equality case, keeps its old owner.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

private theorem rightEqualityCutAfterPort_mem_iff
    (edgeCount blockStart : ℕ)
    (hbinary : blockStart + 1 < edgeCount)
    (ports : List (Fin edgeCount))
    (selected : Fin edgeCount) (edge : Fin (edgeCount - 2)) :
    edge ∈ rightEqualityCutAfterPort edgeCount blockStart hbinary
      ports selected ↔
      (rightEqualityOldSurvivor edgeCount blockStart hbinary edge).val ∈
        ports := by
  rw [(rightEqualityCutAfterPort_perm_surviving
    edgeCount blockStart hbinary ports selected).mem_iff]
  exact rightEqualitySurvivingPorts_mem_iff
    edgeCount blockStart hbinary ports edge

/-- The first output row contains the two cut source rows. -/
theorem rightEqualityPhysicalSpliceCode_firstRow_mem_iff
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length)
    (edge : Fin (base.edgeCount - 2)) :
    edge ∈ (((rightEqualitySpliceLeftRows base blockStart hbinary
      first second)[first.val]?).map Row.ports).getD [] ↔
    (rightEqualityOldSurvivor base.edgeCount blockStart hbinary edge).val ∈
      (base.left.get first).ports ∨
    (rightEqualityOldSurvivor base.edgeCount blockStart hbinary edge).val ∈
      (base.left.get second).ports := by
  have hrow := rightEqualityPhysicalSpliceCode_firstRow_ports
    base blockStart hbinary selected first second
  change ((rightEqualitySpliceLeftRows base blockStart hbinary
    first second)[first.val]?).map Row.ports = _ at hrow
  rw [hrow]
  simp only [Option.getD_some, List.mem_append]
  rw [rightEqualityCutAfterPort_mem_iff,
    rightEqualityCutAfterPort_mem_iff]

/-- The removed variable's physical placeholder row is empty. -/
theorem rightEqualityPhysicalSpliceCode_secondRow_not_mem
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second : Fin base.left.length)
    (hne : first ≠ second)
    (edge : Fin (base.edgeCount - 2)) :
    edge ∉ (((rightEqualitySpliceLeftRows base blockStart hbinary
      first second)[second.val]?).map Row.ports).getD [] := by
  have hrow := rightEqualityPhysicalSpliceCode_secondRow_ports
    base blockStart hbinary selected first second hne
  change ((rightEqualitySpliceLeftRows base blockStart hbinary
    first second)[second.val]?).map Row.ports = some [] at hrow
  rw [hrow]
  exact List.not_mem_nil

/-- Any other row retains exactly the old survivor edges. -/
theorem rightEqualityPhysicalSpliceCode_otherRow_mem_iff
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (first second index : Fin base.left.length)
    (hfirst : index ≠ first) (hsecond : index ≠ second)
    (edge : Fin (base.edgeCount - 2)) :
    edge ∈ (((rightEqualitySpliceLeftRows base blockStart hbinary
      first second)[index.val]?).map Row.ports).getD [] ↔
    (rightEqualityOldSurvivor base.edgeCount blockStart hbinary edge).val ∈
      (base.left.get index).ports := by
  have hrow := rightEqualityPhysicalSpliceCode_otherRow_ports
    base blockStart hbinary selected first second index hfirst hsecond
  change ((rightEqualitySpliceLeftRows base blockStart hbinary
    first second)[index.val]?).map Row.ports = _ at hrow
  rw [hrow]
  simp only [Option.getD_some]
  exact rightEqualitySurvivingPorts_mem_iff _ _ _ _ _

/-- Self-equality deletion never changes an edge's variable owner. -/
theorem rightEqualityPhysicalSelfEraseCode_leftRow_mem_iff
    (base : RawCode) (blockStart : ℕ)
    (hbinary : blockStart + 1 < base.edgeCount)
    (selected : Fin base.right.length)
    (index : Fin base.left.length)
    (edge : Fin (base.edgeCount - 2)) :
    edge ∈ (((rightEqualityPhysicalSelfEraseCode base blockStart hbinary
      selected).left[index.val]?).map Row.ports).getD [] ↔
    (rightEqualityOldSurvivor base.edgeCount blockStart hbinary edge).val ∈
      (base.left.get index).ports := by
  rw [rightEqualityPhysicalSelfEraseCode_leftRow]
  rw [List.getElem?_eq_getElem index.isLt]
  simp only [Option.map_some]
  exact rightEqualitySurvivingPorts_mem_iff _ _ _ _ _

end SymPlGH.Bridge
