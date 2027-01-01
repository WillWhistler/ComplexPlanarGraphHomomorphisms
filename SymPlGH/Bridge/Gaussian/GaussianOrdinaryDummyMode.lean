module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCompiledNumericModes
public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryPrincipalLocalCells
public import SymPlGH.Algorithm.Pfaffian.OddClosedBlockZero

/-!
# The padded ordinary auxiliary mode is isolated

All actual vertex records use the unpadded physical and auxiliary
range. When the auxiliary total is odd, the compiler adds one more
numeric mode. The following exact bounds identify that mode as absent
from every local record, independently of any chart coefficient.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open SymPlGH.Problem.Matching
open scoped Classical

variable {P : Presentation 2}

/-- Every numeric index in every actual placed vertex block is
strictly below the unpadded augmented mode count. -/
theorem ordinaryNumericPlacedBlockIndex_lt_unpadded
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hwell : code.WellFormed P.palette)
    (block : NumericPlacedBlock P.K)
    (hblock : block ∈ rawCodeOrdinaryNumericPlacedBlocks tables code)
    (index : ℕ)
    (hindex : index ∈ block.indices) :
    index < 2 * code.edgeCount +
      ((rawCodeOrdinaryAuxiliaryTokensProgram tables).run
        code).length := by
  have hflatten : index ∈
      ((rawCodeOrdinaryNumericPlacedBlocks tables code).map
        NumericPlacedBlock.indices).flatten := by
    apply List.mem_flatten.mpr
    exact ⟨block.indices, List.mem_map.mpr
      ⟨block, hblock, rfl⟩, hindex⟩
  rw [rawCodeOrdinaryNumericPlacedBlocks_indices_allOne
    tables code hwell,
    numericInterleavedBlocks_flatten] at hflatten
  obtain ⟨letter, hletter, rfl⟩ := List.mem_map.mp hflatten
  exact ordinaryCompiledNumericMode_lt_unpadded
    tables code hwell (fun _ => 1) letter hletter

end SymPlGH.Bridge.Gaussian
