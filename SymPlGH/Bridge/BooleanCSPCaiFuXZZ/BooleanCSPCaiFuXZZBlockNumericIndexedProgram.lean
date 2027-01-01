module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZBlockNumericRowProgram
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.NaturalMultiplication

/-! A source-paid occurrence-major traversal of XZZ replacement blocks.
The indexed row host supplies the exact zero-based occurrence number;
each local edge row is printed with its own private-vertex offset. -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev U_booleanCSPCaiFuXZZBlockNumericIndexedProgram := SymPlGH.unaryNatBitEncoding
abbrev N_booleanCSPCaiFuXZZBlockNumericIndexedProgram := SymPlGH.natBitEncoding
abbrev BooleanCSPCaiFuXZZBlockNumericIndexedProgram.NN := SymPlGH.prodBitEncoding N_booleanCSPCaiFuXZZBlockNumericIndexedProgram N_booleanCSPCaiFuXZZBlockNumericIndexedProgram
open BooleanCSPCaiFuXZZBlockNumericIndexedProgram
abbrev Row_booleanCSPCaiFuXZZBlockNumericIndexedProgram := SymPlGH.listBitEncoding NN
abbrev Retained_booleanCSPCaiFuXZZBlockNumericIndexedProgram := SymPlGH.prodBitEncoding U_booleanCSPCaiFuXZZBlockNumericIndexedProgram
  (SymPlGH.prodBitEncoding Row_booleanCSPCaiFuXZZBlockNumericIndexedProgram NN)
abbrev BooleanCSPCaiFuXZZBlockNumericIndexedProgram.Indexed := SymPlGH.prodBitEncoding N_booleanCSPCaiFuXZZBlockNumericIndexedProgram NN
abbrev BooleanCSPCaiFuXZZBlockNumericIndexedProgram.ClientInput := SymPlGH.prodBitEncoding Retained_booleanCSPCaiFuXZZBlockNumericIndexedProgram Indexed

noncomputable def xzzNumericIndexedBlockClient :
    Program
      ((ℕ × (List (ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × (ℕ × ℕ)))
      (List (ℕ × ℕ)) ClientInput Row_booleanCSPCaiFuXZZBlockNumericIndexedProgram := by
  let retained := projectFirst Retained_booleanCSPCaiFuXZZBlockNumericIndexedProgram Indexed
  let entry := projectSecond Retained_booleanCSPCaiFuXZZBlockNumericIndexedProgram Indexed
  let hostCount := (projectFirst U_booleanCSPCaiFuXZZBlockNumericIndexedProgram (SymPlGH.prodBitEncoding Row_booleanCSPCaiFuXZZBlockNumericIndexedProgram NN)).comp retained
  let retainedTail := (projectSecond U_booleanCSPCaiFuXZZBlockNumericIndexedProgram (SymPlGH.prodBitEncoding Row_booleanCSPCaiFuXZZBlockNumericIndexedProgram NN)).comp retained
  let localEdges := (projectFirst Row_booleanCSPCaiFuXZZBlockNumericIndexedProgram NN).comp retainedTail
  let offsetCount := (projectSecond Row_booleanCSPCaiFuXZZBlockNumericIndexedProgram NN).comp retainedTail
  let offset := (projectFirst N_booleanCSPCaiFuXZZBlockNumericIndexedProgram N_booleanCSPCaiFuXZZBlockNumericIndexedProgram).comp offsetCount
  let privateCount := (projectSecond N_booleanCSPCaiFuXZZBlockNumericIndexedProgram N_booleanCSPCaiFuXZZBlockNumericIndexedProgram).comp offsetCount
  let index := (projectFirst N_booleanCSPCaiFuXZZBlockNumericIndexedProgram NN).comp entry
  let hostEdge := (projectSecond N_booleanCSPCaiFuXZZBlockNumericIndexedProgram NN).comp entry
  let base := add.comp
    (offset.fanout (multiplication.comp (index.fanout privateCount)))
  exact xzzNumericBlockRowProgram.comp
    ((hostCount.fanout (hostEdge.fanout base)).fanout localEdges)

@[simp] theorem xzzNumericIndexedBlockClient_run
    (hostCount : ℕ) (localEdges : List (ℕ × ℕ))
    (offset privateCount index : ℕ) (hostEdge : ℕ × ℕ) :
    xzzNumericIndexedBlockClient.run
      ((hostCount, (localEdges, (offset, privateCount))),
        (index, hostEdge)) =
      localEdges.map
        (xzzNumericBlockEdge hostCount hostEdge
          (offset + index * privateCount)) := by
  simp [xzzNumericIndexedBlockClient]

/-- Every host-edge occurrence prints one ordered local block edge row.
The full output is occurrence major and then local-edge major, with a
fixed private-vertex stride paid by the retained input word. -/
noncomputable def xzzNumericIndexedBlockRowsProgram :
    Program
      ((ℕ × (List (ℕ × ℕ) × (ℕ × ℕ))) × List (ℕ × ℕ))
      (List (ℕ × ℕ))
      (SymPlGH.prodBitEncoding Retained_booleanCSPCaiFuXZZBlockNumericIndexedProgram Row_booleanCSPCaiFuXZZBlockNumericIndexedProgram) Row_booleanCSPCaiFuXZZBlockNumericIndexedProgram :=
  (flattenFramedList NN).comp
    (indexedRetainedWordRow xzzNumericIndexedBlockClient)

/-- The indexed block rows program writes the shifted rows of a block. -/
theorem xzzNumericIndexedBlockRowsProgram_run
    (hostCount : ℕ) (localEdges : List (ℕ × ℕ))
    (offset privateCount : ℕ) (hostEdges : List (ℕ × ℕ)) :
    xzzNumericIndexedBlockRowsProgram.run
      ((hostCount, (localEdges, (offset, privateCount))), hostEdges) =
      (hostEdges.mapIdx fun index hostEdge =>
        localEdges.map
          (xzzNumericBlockEdge hostCount hostEdge
            (offset + index * privateCount))).flatten := by
  simp [xzzNumericIndexedBlockRowsProgram]

end SymPlGH.Bridge
