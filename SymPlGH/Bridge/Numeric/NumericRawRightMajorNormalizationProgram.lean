module

public import SymPlGH.Bridge.RawCodeRightMajorNormalization
public import SymPlGH.Bridge.Numeric.NumericUndirectedFirstRemovableRootProgram
public import SymPlGH.Bridge.Numeric.NumericRawComponentEdgeSelectionProgram
public import SymPlGH.Statement.RelabelMachine
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# Costed right-major normalization of a numeric incidence code

The image table records the first position of every old edge name in the
flattened right-shore port word. On complete incidence codes each name
occurs exactly once, so this table is the right-major edge permutation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev N_numericRawRightMajorNormalizationProgram := natBitEncoding
abbrev LN_numericRawRightMajorNormalizationProgram := listBitEncoding N_numericRawRightMajorNormalizationProgram
private abbrev Rows := listBitEncoding numericRowBitEncoding

/-- The ordered numeric edge names on the right shore. -/
noncomputable def numericRawRightPortWordProgram :
    Program NumericCode (List ℕ) numericCodeBitEncoding LN_numericRawRightMajorNormalizationProgram :=
  (flattenFramedList N_numericRawRightMajorNormalizationProgram).comp
    ((mapFramedList (projectSecond N_numericRawRightMajorNormalizationProgram LN_numericRawRightMajorNormalizationProgram)).comp
      (numericSideProgram true))

/-- The right port word concatenates the ports of the right rows. -/
@[simp] theorem numericRawRightPortWordProgram_run
    (raw : NumericCode) :
    numericRawRightPortWordProgram.run raw =
      raw.2.2.flatMap Prod.snd := by
  simp [numericRawRightPortWordProgram,
    numericSideProgram, projectSecond, List.flatMap_def]

/-- For each right-shore edge name, its first row-major port position. -/
noncomputable def numericRawRightMajorImagesProgram :
    Program NumericCode (List ℕ) numericCodeBitEncoding LN_numericRawRightMajorNormalizationProgram := by
  let word := numericRawRightPortWordProgram
  let positions := numericFramedIndexRowProgram.comp word
  let lookup : Program (List ℕ × ℕ) ℕ
      (prodBitEncoding LN_numericRawRightMajorNormalizationProgram N_numericRawRightMajorNormalizationProgram) N_numericRawRightMajorNormalizationProgram :=
    (firstIndexFramedList N_numericRawRightMajorNormalizationProgram).comp (swapProduct LN_numericRawRightMajorNormalizationProgram N_numericRawRightMajorNormalizationProgram)
  exact (retainedWordRow lookup).comp
    (word.fanout positions)

/-- The right-major images program computes the new number of each edge. -/
@[simp] theorem numericRawRightMajorImagesProgram_run
    (raw : NumericCode) :
    numericRawRightMajorImagesProgram.run raw =
      (List.range (raw.2.2.flatMap Prod.snd).length).map
        (raw.2.2.flatMap Prod.snd).idxOf := by
  simp [numericRawRightMajorImagesProgram,
    numericFramedIndexRowProgram_run]

/-- Apply the source-paid right-major edge-name table to both shores. -/
noncomputable def numericRawRightMajorCodeProgram :
    Program NumericCode NumericCode
      numericCodeBitEncoding numericCodeBitEncoding :=
  numericCodeRelabelProgram.comp
    (numericRawRightMajorImagesProgram.fanout
      (Program.identity numericCodeBitEncoding))

/-- The right-major program relabels the edges in right-major order. -/
@[simp] theorem numericRawRightMajorCodeProgram_run
    (raw : NumericCode) :
    numericRawRightMajorCodeProgram.run raw =
      raw.relabel (numericRawRightMajorImagesProgram.run raw) := rfl

/-- The physical numeric right word is the value projection of typed ports. -/
theorem numericRawRightPortWordProgram_typed
    (code : RawCode) :
    numericRawRightPortWordProgram.run code.toNumeric =
      (sidePorts code.right).map Fin.val := by
  simp [numericRawRightPortWordProgram_run,
    RawCode.toNumeric, Row.toNumeric, sidePorts,
    List.flatMap_map, ← List.map_flatMap]

/-- On complete incidence, first-position lookup is exactly the finite
right-major edge permutation table. -/
theorem numericRawRightMajorImagesProgram_typed
    (code : RawCode)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    numericRawRightMajorImagesProgram.run code.toNumeric =
      List.ofFn (fun edge : Fin code.edgeCount =>
        (rawCodeRightMajorPermutation code hright edge).val) := by
  let ports := sidePorts code.right
  have hports :
      numericRawRightPortWordProgram.run code.toNumeric =
        ports.map Fin.val :=
    numericRawRightPortWordProgram_typed code
  have hlen : ports.length = code.edgeCount :=
    sidePorts_length_of_count_one code.right hright
  have hnodup : ports.Nodup :=
    List.nodup_iff_count_eq_one.mpr (fun edge _ => hright edge)
  have hnumericNodup : (ports.map Fin.val).Nodup :=
    hnodup.map Fin.val_injective
  apply List.ext_getElem
  · simp [numericRawRightMajorImagesProgram_run,
      ← numericRawRightPortWordProgram_run, hports, hlen]
  · intro index hleft hrightIndex
    have hedge : index < code.edgeCount := by
      simpa [numericRawRightMajorImagesProgram_run,
        ← numericRawRightPortWordProgram_run, hports, hlen] using hleft
    let edge : Fin code.edgeCount := ⟨index, hedge⟩
    have hmem : edge ∈ ports := by
      apply List.count_pos_iff.mp
      rw [hright edge]
      omega
    let position : Fin ports.length :=
      ⟨ports.idxOf edge, List.idxOf_lt_length_iff.mpr hmem⟩
    have hget : ports.get position = edge :=
      List.idxOf_get position.isLt
    have hindex : (ports.map Fin.val).idxOf edge.val = position.val := by
      let mapped : Fin (ports.map Fin.val).length :=
        ⟨position.val, by simpa using position.isLt⟩
      have hmapped : (ports.map Fin.val).get mapped = edge.val := by
        simpa [mapped, List.get_eq_getElem] using congrArg Fin.val hget
      rw [← hmapped]
      exact List.get_idxOf hnumericNodup mapped
    have hrename := rawCodeRightMajorPermutation_get code hright position
    rw [hget] at hrename
    have hrenameVal := congrArg Fin.val hrename
    simp only [Fin.val_cast] at hrenameVal
    simpa [numericRawRightMajorImagesProgram_run,
      ← numericRawRightPortWordProgram_run, hports,
      List.getElem_map, List.getElem_range,
      List.getElem_ofFn, edge, hindex] using hrenameVal.symm

/-- The costed numeric output is precisely a typed edge renaming on
every complete incidence code. -/
theorem numericRawRightMajorCodeProgram_typed
    (code : RawCode)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    numericRawRightMajorCodeProgram.run code.toNumeric =
      (code.renameEdges
        (rawCodeRightMajorPermutation code hright)).toNumeric := by
  rw [numericRawRightMajorCodeProgram_run,
    numericRawRightMajorImagesProgram_typed,
    rawCode_toNumeric_renameEdges]

/-- Extract a numeric component and normalize its edge names to the
right-shore row-major order, with both passes charged to TM2. -/
noncomputable def numericRawComponentRightMajorCodeProgram :
    Program (NumericCode × ℕ) NumericCode
      (prodBitEncoding numericCodeBitEncoding N_numericRawRightMajorNormalizationProgram)
      numericCodeBitEncoding :=
  numericRawRightMajorCodeProgram.comp numericRawComponentCodeProgram

/-- The component right-major program applies right-major normalization to the component code of
    `key`. -/
@[simp] theorem numericRawComponentRightMajorCodeProgram_run
    (raw : NumericCode) (key : ℕ) :
    numericRawComponentRightMajorCodeProgram.run (raw, key) =
      numericRawRightMajorCodeProgram.run
        (numericRawComponentCodeProgram.run (raw, key)) := rfl


end SymPlGH.Bridge
