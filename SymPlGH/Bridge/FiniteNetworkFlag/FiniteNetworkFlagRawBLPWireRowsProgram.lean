module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawBLPWireCellProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTriangleCandidatesProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid compact BLP wire rows

The physical wire frame is scanned in its canonical order. Each wire
row prints its two endpoint vertices and one totalized label cell for
each physically supplied tuple row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawBLPWireRowsProgram := natBitEncoding
private abbrev LN := listBitEncoding N_finiteNetworkFlagRawBLPWireRowsProgram
abbrev Raw_finiteNetworkFlagRawBLPWireRowsProgram := finiteNetworkFlagRawInputEncoding
abbrev FiniteNetworkFlagRawBLPWireRowsProgram.RN := prodBitEncoding Raw_finiteNetworkFlagRawBLPWireRowsProgram N_finiteNetworkFlagRawBLPWireRowsProgram
open FiniteNetworkFlagRawBLPWireRowsProgram
abbrev RNN := prodBitEncoding RN N_finiteNetworkFlagRawBLPWireRowsProgram
abbrev FiniteNetworkFlagRawBLPWireRowsProgram.NN := prodBitEncoding N_finiteNetworkFlagRawBLPWireRowsProgram N_finiteNetworkFlagRawBLPWireRowsProgram
abbrev FiniteNetworkFlagRawBLPWireRowsProgram.Cell := prodBitEncoding NN N_finiteNetworkFlagRawBLPWireRowsProgram
abbrev LCell := listBitEncoding Cell
abbrev FiniteNetworkFlagRawBLPWireRowsProgram.WireRow := prodBitEncoding NN LCell

/-- Reassociate one retained physical wire with one tuple index. -/
noncomputable def finiteNetworkFlagRawBLPWireCellClient :
    Program ((FiniteNetworkFlagRawInput × ℕ) × ℕ)
      ((ℕ × ℕ) × ℕ)
      RNN Cell := by
  let retained : Program _ _ RNN RN := projectFirst RN N_finiteNetworkFlagRawBLPWireRowsProgram
  let raw : Program _ _ RNN Raw_finiteNetworkFlagRawBLPWireRowsProgram :=
    (projectFirst Raw_finiteNetworkFlagRawBLPWireRowsProgram N_finiteNetworkFlagRawBLPWireRowsProgram).comp retained
  let wire : Program _ _ RNN N_finiteNetworkFlagRawBLPWireRowsProgram :=
    (projectSecond Raw_finiteNetworkFlagRawBLPWireRowsProgram N_finiteNetworkFlagRawBLPWireRowsProgram).comp retained
  let tuple : Program _ _ RNN N_finiteNetworkFlagRawBLPWireRowsProgram := projectSecond RN N_finiteNetworkFlagRawBLPWireRowsProgram
  exact finiteNetworkFlagRawBLPWireCellProgram.comp
    (raw.fanout (wire.fanout tuple))

/-- The wire cell client computes one cell of the wire row. -/
@[simp] theorem finiteNetworkFlagRawBLPWireCellClient_run
    (input : FiniteNetworkFlagRawInput) (wire tuple : ℕ) :
    finiteNetworkFlagRawBLPWireCellClient.run
      ((input, wire), tuple) =
        finiteNetworkFlagRawBLPWireCellProgram.run
          (input, (wire, tuple)) := by
  simp [finiteNetworkFlagRawBLPWireCellClient]

/-- A single wire's compact BLP row in physical source order. -/
noncomputable def finiteNetworkFlagRawBLPWireRowProgram :
    Program (FiniteNetworkFlagRawInput × ℕ)
      ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ))
      RN WireRow := by
  let raw : Program _ _ RN Raw_finiteNetworkFlagRawBLPWireRowsProgram := projectFirst Raw_finiteNetworkFlagRawBLPWireRowsProgram N_finiteNetworkFlagRawBLPWireRowsProgram
  let wire : Program _ _ RN N_finiteNetworkFlagRawBLPWireRowsProgram := projectSecond Raw_finiteNetworkFlagRawBLPWireRowsProgram N_finiteNetworkFlagRawBLPWireRowsProgram
  let zero : Program _ _ RN N_finiteNetworkFlagRawBLPWireRowsProgram := constant RN N_finiteNetworkFlagRawBLPWireRowsProgram 0
  let rawWireTuple : Program _ _ RN (prodBitEncoding Raw_finiteNetworkFlagRawBLPWireRowsProgram NN) :=
    raw.fanout (wire.fanout zero)
  let positive : Program _ _ RN N_finiteNetworkFlagRawBLPWireRowsProgram :=
    finiteNetworkFlagRawEndVertexProgram.comp
      ((finiteNetworkFlagRawWireTupleCandidateProgram false).comp
        rawWireTuple)
  let negative : Program _ _ RN N_finiteNetworkFlagRawBLPWireRowsProgram :=
    finiteNetworkFlagRawEndVertexProgram.comp
      ((finiteNetworkFlagRawWireTupleCandidateProgram true).comp
        rawWireTuple)
  let cells : Program _ _ RN LCell :=
    (retainedWordRow finiteNetworkFlagRawBLPWireCellClient).comp
      ((Program.identity RN).fanout
        (finiteNetworkFlagRawTupleIndicesProgram.comp raw))
  exact (positive.fanout negative).fanout cells

/-- Every physical wire row, preserving the canonical wire order. -/
noncomputable def finiteNetworkFlagRawBLPWireRowsProgram :
    Program FiniteNetworkFlagRawInput
      (List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)))
      Raw_finiteNetworkFlagRawBLPWireRowsProgram (listBitEncoding WireRow) :=
  (retainedWordRow finiteNetworkFlagRawBLPWireRowProgram).comp
    ((Program.identity Raw_finiteNetworkFlagRawBLPWireRowsProgram).fanout
      finiteNetworkFlagRawWireIndicesProgram)

/-- The wire rows program computes the rows of all wires. -/
@[simp] theorem finiteNetworkFlagRawBLPWireRowsProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawBLPWireRowsProgram.run input =
      (List.range input.1.pairingWireList.length).map
        (fun wire =>
          finiteNetworkFlagRawBLPWireRowProgram.run (input, wire)) := by
  simp [finiteNetworkFlagRawBLPWireRowsProgram]

end SymPlGH.Bridge
