module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTotalLabelProgram
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Physical BLP wire-tuple cell

The compact BLP row for one wire lists every tuple's occurrence and
its two endpoint labels. Off-occurrence endpoint labels use the
guarded zero convention of the decoded finite BLP.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawBLPWireCellProgram := natBitEncoding
abbrev B_finiteNetworkFlagRawBLPWireCellProgram := boolBitEncoding
abbrev FiniteNetworkFlagRawBLPWireCellProgram.LN := listBitEncoding N_finiteNetworkFlagRawBLPWireCellProgram
open FiniteNetworkFlagRawBLPWireCellProgram
abbrev Row_finiteNetworkFlagRawBLPWireCellProgram := prodBitEncoding N_finiteNetworkFlagRawBLPWireCellProgram LN
abbrev FiniteNetworkFlagRawBLPWireCellProgram.LRow := listBitEncoding Row_finiteNetworkFlagRawBLPWireCellProgram
abbrev Raw_finiteNetworkFlagRawBLPWireCellProgram := finiteNetworkFlagRawInputEncoding
abbrev FiniteNetworkFlagRawBLPWireCellProgram.Tail := prodBitEncoding
  (listBitEncoding unitBitEncoding) LRow
abbrev FiniteNetworkFlagRawBLPWireCellProgram.NN := prodBitEncoding N_finiteNetworkFlagRawBLPWireCellProgram N_finiteNetworkFlagRawBLPWireCellProgram
abbrev Input_finiteNetworkFlagRawBLPWireCellProgram := prodBitEncoding Raw_finiteNetworkFlagRawBLPWireCellProgram NN
abbrev FiniteNetworkFlagRawBLPWireCellProgram.NB := prodBitEncoding N_finiteNetworkFlagRawBLPWireCellProgram B_finiteNetworkFlagRawBLPWireCellProgram
abbrev FiniteNetworkFlagRawBLPWireCellProgram.NBB := prodBitEncoding NB B_finiteNetworkFlagRawBLPWireCellProgram
abbrev FiniteNetworkFlagRawBLPWireCellProgram.Candidate := prodBitEncoding NBB N_finiteNetworkFlagRawBLPWireCellProgram
abbrev FiniteNetworkFlagRawBLPWireCellProgram.Cell := prodBitEncoding NN N_finiteNetworkFlagRawBLPWireCellProgram

/-- Reframe a physical wire/tuple pair as an endpoint candidate with
fixed end and face side bits. -/
noncomputable def finiteNetworkFlagRawWireTupleCandidateProgram
    (endSide : Bool) :
    Program (FiniteNetworkFlagRawInput × (ℕ × ℕ))
      (FiniteNetworkFlagRawInput ×
        (((ℕ × Bool) × Bool) × ℕ))
      Input_finiteNetworkFlagRawBLPWireCellProgram (prodBitEncoding Raw_finiteNetworkFlagRawBLPWireCellProgram Candidate) := by
  let source : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram Raw_finiteNetworkFlagRawBLPWireCellProgram := projectFirst Raw_finiteNetworkFlagRawBLPWireCellProgram NN
  let indices : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram NN := projectSecond Raw_finiteNetworkFlagRawBLPWireCellProgram NN
  let wire : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram N_finiteNetworkFlagRawBLPWireCellProgram :=
    (projectFirst N_finiteNetworkFlagRawBLPWireCellProgram N_finiteNetworkFlagRawBLPWireCellProgram).comp indices
  let tuple : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram N_finiteNetworkFlagRawBLPWireCellProgram :=
    (projectSecond N_finiteNetworkFlagRawBLPWireCellProgram N_finiteNetworkFlagRawBLPWireCellProgram).comp indices
  let endBit : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram B_finiteNetworkFlagRawBLPWireCellProgram :=
    constant Input_finiteNetworkFlagRawBLPWireCellProgram B_finiteNetworkFlagRawBLPWireCellProgram endSide
  let faceBit : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram B_finiteNetworkFlagRawBLPWireCellProgram :=
    constant Input_finiteNetworkFlagRawBLPWireCellProgram B_finiteNetworkFlagRawBLPWireCellProgram false
  let candidate : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram Candidate :=
    ((wire.fanout endBit).fanout faceBit).fanout tuple
  exact source.fanout candidate

/-- The wire tuple candidate program computes the candidates at one end of a wire. -/
@[simp] theorem finiteNetworkFlagRawWireTupleCandidateProgram_run
    (endSide : Bool) (input : FiniteNetworkFlagRawInput)
    (wire tuple : ℕ) :
    (finiteNetworkFlagRawWireTupleCandidateProgram endSide).run
      (input, (wire, tuple)) =
        (input, (((wire, endSide), false), tuple)) := by
  simp [finiteNetworkFlagRawWireTupleCandidateProgram]

/-- Source-paid compact BLP cell for one wire and tuple. -/
noncomputable def finiteNetworkFlagRawBLPWireCellProgram :
    Program (FiniteNetworkFlagRawInput × (ℕ × ℕ))
      ((ℕ × ℕ) × ℕ) Input_finiteNetworkFlagRawBLPWireCellProgram Cell := by
  let source : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram Raw_finiteNetworkFlagRawBLPWireCellProgram := projectFirst Raw_finiteNetworkFlagRawBLPWireCellProgram NN
  let indices : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram NN := projectSecond Raw_finiteNetworkFlagRawBLPWireCellProgram NN
  let tuple : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram N_finiteNetworkFlagRawBLPWireCellProgram :=
    (projectSecond N_finiteNetworkFlagRawBLPWireCellProgram N_finiteNetworkFlagRawBLPWireCellProgram).comp indices
  let tail : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram Tail :=
    (projectSecond ShapeCode.rawBackedBitEncoding Tail).comp source
  let rows : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram LRow :=
    (projectSecond (listBitEncoding unitBitEncoding) LRow).comp tail
  let row : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram Row_finiteNetworkFlagRawBLPWireCellProgram :=
    (selectFramedListGetD Row_finiteNetworkFlagRawBLPWireCellProgram (0, [])).comp (tuple.fanout rows)
  let occurrence : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram N_finiteNetworkFlagRawBLPWireCellProgram :=
    (projectFirst N_finiteNetworkFlagRawBLPWireCellProgram LN).comp row
  let positive : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram N_finiteNetworkFlagRawBLPWireCellProgram :=
    finiteNetworkFlagRawTotalLabelProgram.comp
      (finiteNetworkFlagRawWireTupleCandidateProgram false)
  let negative : Program _ _ Input_finiteNetworkFlagRawBLPWireCellProgram N_finiteNetworkFlagRawBLPWireCellProgram :=
    finiteNetworkFlagRawTotalLabelProgram.comp
      (finiteNetworkFlagRawWireTupleCandidateProgram true)
  exact (occurrence.fanout positive).fanout negative

end SymPlGH.Bridge
