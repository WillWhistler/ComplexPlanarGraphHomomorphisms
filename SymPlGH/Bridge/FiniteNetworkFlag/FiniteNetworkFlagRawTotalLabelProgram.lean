module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawEndpointFinite
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Natural

/-!
# Totalized physical endpoint label

The finite BLP interface assigns label zero to a tuple at ports of a
different occurrence. Its physical compact source must print the same
zero, even when the tuple row has unrelated local labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawTotalLabelProgram := natBitEncoding
abbrev B_finiteNetworkFlagRawTotalLabelProgram := boolBitEncoding
abbrev FiniteNetworkFlagRawTotalLabelProgram.LN := listBitEncoding N_finiteNetworkFlagRawTotalLabelProgram
open FiniteNetworkFlagRawTotalLabelProgram
abbrev Row_finiteNetworkFlagRawTotalLabelProgram := prodBitEncoding N_finiteNetworkFlagRawTotalLabelProgram LN
abbrev FiniteNetworkFlagRawTotalLabelProgram.LRow := listBitEncoding Row_finiteNetworkFlagRawTotalLabelProgram
abbrev Raw_finiteNetworkFlagRawTotalLabelProgram := finiteNetworkFlagRawInputEncoding
abbrev FiniteNetworkFlagRawTotalLabelProgram.Tail := prodBitEncoding
  (listBitEncoding unitBitEncoding) LRow
abbrev FiniteNetworkFlagRawTotalLabelProgram.NB := prodBitEncoding N_finiteNetworkFlagRawTotalLabelProgram B_finiteNetworkFlagRawTotalLabelProgram
abbrev FiniteNetworkFlagRawTotalLabelProgram.NBB := prodBitEncoding NB B_finiteNetworkFlagRawTotalLabelProgram
abbrev FiniteNetworkFlagRawTotalLabelProgram.Candidate := prodBitEncoding NBB N_finiteNetworkFlagRawTotalLabelProgram
abbrev Input_finiteNetworkFlagRawTotalLabelProgram := prodBitEncoding Raw_finiteNetworkFlagRawTotalLabelProgram Candidate

/-- Source-paid label at a physical endpoint, zero off the tuple's
occurrence. -/
noncomputable def finiteNetworkFlagRawTotalLabelProgram :
    Program (FiniteNetworkFlagRawInput ×
      (((ℕ × Bool) × Bool) × ℕ)) ℕ Input_finiteNetworkFlagRawTotalLabelProgram N_finiteNetworkFlagRawTotalLabelProgram := by
  let source : Program _ _ Input_finiteNetworkFlagRawTotalLabelProgram Raw_finiteNetworkFlagRawTotalLabelProgram := projectFirst Raw_finiteNetworkFlagRawTotalLabelProgram Candidate
  let candidate : Program _ _ Input_finiteNetworkFlagRawTotalLabelProgram Candidate := projectSecond Raw_finiteNetworkFlagRawTotalLabelProgram Candidate
  let tuple : Program _ _ Input_finiteNetworkFlagRawTotalLabelProgram N_finiteNetworkFlagRawTotalLabelProgram :=
    (projectSecond NBB N_finiteNetworkFlagRawTotalLabelProgram).comp candidate
  let tail : Program _ _ Input_finiteNetworkFlagRawTotalLabelProgram Tail :=
    (projectSecond ShapeCode.rawBackedBitEncoding Tail).comp source
  let rows : Program _ _ Input_finiteNetworkFlagRawTotalLabelProgram LRow :=
    (projectSecond (listBitEncoding unitBitEncoding) LRow).comp tail
  let row : Program _ _ Input_finiteNetworkFlagRawTotalLabelProgram Row_finiteNetworkFlagRawTotalLabelProgram :=
    (selectFramedListGetD Row_finiteNetworkFlagRawTotalLabelProgram (0, [])).comp (tuple.fanout rows)
  let occurrence : Program _ _ Input_finiteNetworkFlagRawTotalLabelProgram N_finiteNetworkFlagRawTotalLabelProgram :=
    (projectFirst N_finiteNetworkFlagRawTotalLabelProgram LN).comp row
  let endpoint : Program _ _ Input_finiteNetworkFlagRawTotalLabelProgram N_finiteNetworkFlagRawTotalLabelProgram :=
    finiteNetworkFlagRawEndVertexProgram
  let same : Program _ _ Input_finiteNetworkFlagRawTotalLabelProgram boolBitEncoding :=
    equal.comp (occurrence.fanout endpoint)
  let zero : Program _ _ Input_finiteNetworkFlagRawTotalLabelProgram N_finiteNetworkFlagRawTotalLabelProgram := constant Input_finiteNetworkFlagRawTotalLabelProgram N_finiteNetworkFlagRawTotalLabelProgram 0
  exact (selectByBool N_finiteNetworkFlagRawTotalLabelProgram).comp
    (same.fanout (finiteNetworkFlagRawEndLabelProgram.fanout zero))

end SymPlGH.Bridge
