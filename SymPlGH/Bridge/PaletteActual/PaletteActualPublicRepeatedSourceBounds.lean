module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalFactorBudget
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctSourceCap
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedInstanceRows

/-!
# Source length bounds for repeated CSP factors

The literal occurrence scope is stored as a framed list inside the
public CSP input. Hence both its length and the declared global width
are paid by source bits, even when variable IDs repeat.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- Every literal scope length is bounded by the complete source
encoding. No distinct-variable assumption is used. -/
theorem publicRepeated_scope_length_le_source_size
    {L : WeightedLanguage F d}
    (source : PublicRepeatedInstanceInput L)
    (item : RawConstraint)
    (hitem : item ∈ source.val.constraints) :
    item.scope.length ≤
      (publicRepeatedInstanceInputBitEncoding L).size source := by
  have hscope := length_le_listBitEncodingSize
    natBitEncoding item.scope
  have hitemSize := elementSize_le_listBitEncodingSize
    RawConstraint.bitEncoding hitem
  change item.scope.length ≤
    (listBitEncoding natBitEncoding).size item.scope at hscope
  rw [RawConstraint.bitEncoding_size] at hitemSize
  change item.scope.length ≤
    RawInstance.complexityBitEncoding.size source.val
  rw [RawInstance.complexityBitEncoding_size]
  omega

/-- The source pays for the global cable as a unary dimension. -/
theorem publicRepeated_global_width_le_source_size
    {L : WeightedLanguage F d}
    (source : PublicRepeatedInstanceInput L) :
    source.val.variableCount ≤
      (publicRepeatedInstanceInputBitEncoding L).size source := by
  change source.val.variableCount ≤
    RawInstance.complexityBitEncoding.size source.val
  exact source.val.variableCount_le_complexityBitEncoding_size

/-- Every canonical row still refers to a literal source occurrence,
so its occurrence width is paid by the same public bitstring. -/
theorem publicRepeated_canonical_scope_length_le_source_size
    {L : WeightedLanguage F d}
    (source : PublicRepeatedInstanceInput L)
    (input : PublicRepeatedScopeInput L)
    (hinput : input ∈ publicRepeatedInstanceCanonicalInputs L source) :
    input.val.val.1.scope.length ≤
      (publicRepeatedInstanceInputBitEncoding L).size source := by
  have hitems := publicRepeatedInstanceCanonicalInputs_items L source
  have hmem : input.val.val.1 ∈ source.val.constraints := by
    rw [← hitems]
    exact List.mem_map.mpr ⟨input, hinput, rfl⟩
  exact publicRepeated_scope_length_le_source_size source _ hmem

end SymPlGH.Bridge
