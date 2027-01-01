module

public import SymPlGH.Bridge.Numeric.NumericRawRightMajorNormalizationProgram
public import SymPlGH.Bridge.Numeric.NumericNativeSelectedVertexRowsProgram
public import SymPlGH.Bridge.RawCodeWholeRowPermutation

/-!
# Costed numeric raw-code row reordering

A physical planar code can be put into the generic CSP writer's
variable and constraint row order by reading source-paid row-index
tables. Each indexed read has an explicit empty-row default on
malformed input. The exact physical case uses permutation tables,
so the default is never selected.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev N_numericRawRowReorderProgram := natBitEncoding
abbrev LN_numericRawRowReorderProgram := listBitEncoding N_numericRawRowReorderProgram
private abbrev LR := listBitEncoding numericRowBitEncoding
abbrev Table_numericRawRowReorderProgram := prodBitEncoding LN_numericRawRowReorderProgram LN_numericRawRowReorderProgram
abbrev Input_numericRawRowReorderProgram := prodBitEncoding numericCodeBitEncoding Table_numericRawRowReorderProgram

/-- Reorder a numeric raw code's left and right rows according to
supplied source indices, preserving edge count and each row's label
and cyclic port order. -/
noncomputable def numericRawRowReorderProgram :
    Program (NumericCode × (List ℕ × List ℕ)) NumericCode
      Input_numericRawRowReorderProgram numericCodeBitEncoding := by
  let raw : Program _ _ Input_numericRawRowReorderProgram numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding Table_numericRawRowReorderProgram
  let table : Program _ _ Input_numericRawRowReorderProgram Table_numericRawRowReorderProgram :=
    projectSecond numericCodeBitEncoding Table_numericRawRowReorderProgram
  let leftIndex : Program _ _ Input_numericRawRowReorderProgram LN_numericRawRowReorderProgram :=
    (projectFirst LN_numericRawRowReorderProgram LN_numericRawRowReorderProgram).comp table
  let rightIndex : Program _ _ Input_numericRawRowReorderProgram LN_numericRawRowReorderProgram :=
    (projectSecond LN_numericRawRowReorderProgram LN_numericRawRowReorderProgram).comp table
  let leftRows := (numericSideProgram false).comp raw
  let rightRows := (numericSideProgram true).comp raw
  let left := (retainedWordRow numericNativeIndexedVertexRowProgram).comp
    (leftRows.fanout leftIndex)
  let right := (retainedWordRow numericNativeIndexedVertexRowProgram).comp
    (rightRows.fanout rightIndex)
  exact ((numericCountProgram).comp raw).fanout (left.fanout right)

/-- The row reorder program reads the rows in the given orders. -/
@[simp] theorem numericRawRowReorderProgram_run
    (raw : NumericCode) (leftIndex rightIndex : List ℕ) :
    numericRawRowReorderProgram.run (raw, (leftIndex, rightIndex)) =
      (raw.1,
        (leftIndex.map fun index => raw.2.1[index]?.getD (0, []),
         rightIndex.map fun index => raw.2.2[index]?.getD (0, []))) := by
  simp [numericRawRowReorderProgram, numericCountProgram,
    numericSideProgram]

/-- On typed permutation tables, the paid machine is exactly the
raw-code row permutation. This includes zero-port rows and repeated
row values, since the index tables name positions. -/
theorem numericRawRowReorderProgram_typed
    (code : RawCode)
    (leftPerm : Equiv.Perm (Fin code.left.length))
    (rightPerm : Equiv.Perm (Fin code.right.length)) :
    numericRawRowReorderProgram.run
      (code.toNumeric,
        (List.ofFn fun target : Fin code.left.length =>
          (leftPerm.symm target).val,
         List.ofFn fun target : Fin code.right.length =>
          (rightPerm.symm target).val)) =
      (code.permuteWholeRows leftPerm rightPerm).toNumeric := by
  change _ = ({ code with
    left := List.ofFn fun target : Fin code.left.length =>
      code.left.get (leftPerm.symm target)
    right := List.ofFn fun target : Fin code.right.length =>
      code.right.get (rightPerm.symm target) } : RawCode).toNumeric
  simp only [numericRawRowReorderProgram_run,
    RawCode.toNumeric, List.map_ofFn]
  congr 1
  apply Prod.ext
  · apply List.ext_getElem
    · simp
    · intro index hleft hright
      simp
  · apply List.ext_getElem
    · simp
    · intro index hleft hright
      simp

end SymPlGH.Bridge
