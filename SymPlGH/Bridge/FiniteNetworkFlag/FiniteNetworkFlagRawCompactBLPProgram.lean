module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawCompactBLPPrefixProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawBLPWireRowsProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawBLPWireCellProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTupleDecode
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawEndpointNatFinite
public import SymPlGH.Bridge.Rational.RationalNetworkBLPRowAnnotationsFinite
/-!
# Source-paid compact BLP word for a checked closed shape

The physical shape and tuple table generate the exact compact BLP
word consumed by the rational row-annotation machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Core

abbrev N_finiteNetworkFlagRawCompactBLPProgram := natBitEncoding
abbrev U_finiteNetworkFlagRawCompactBLPProgram := unitBitEncoding
abbrev FiniteNetworkFlagRawCompactBLPProgram.LN := listBitEncoding N_finiteNetworkFlagRawCompactBLPProgram
open FiniteNetworkFlagRawCompactBLPProgram
abbrev FiniteNetworkFlagRawCompactBLPProgram.NN := prodBitEncoding N_finiteNetworkFlagRawCompactBLPProgram N_finiteNetworkFlagRawCompactBLPProgram
abbrev FiniteNetworkFlagRawCompactBLPProgram.Cell := prodBitEncoding NN N_finiteNetworkFlagRawCompactBLPProgram
abbrev FiniteNetworkFlagRawCompactBLPProgram.WireRow := prodBitEncoding NN (listBitEncoding Cell)
abbrev LWireRow := listBitEncoding WireRow
abbrev Raw_finiteNetworkFlagRawCompactBLPProgram := finiteNetworkFlagRawInputEncoding
abbrev FiniteNetworkFlagRawCompactBLPProgram.VOcc := prodBitEncoding (listBitEncoding U_finiteNetworkFlagRawCompactBLPProgram) LN
abbrev FiniteNetworkFlagRawCompactBLPProgram.Prefix := prodBitEncoding VOcc (listBitEncoding U_finiteNetworkFlagRawCompactBLPProgram)
abbrev FiniteNetworkFlagRawCompactBLPProgram.Compact := prodBitEncoding VOcc
  (prodBitEncoding (listBitEncoding U_finiteNetworkFlagRawCompactBLPProgram) LWireRow)

/-- Assemble the compact BLP source from its physical prefix and
wire-end rows. -/
noncomputable def finiteNetworkFlagRawCompactBLPProgram :
    Program FiniteNetworkFlagRawInput
      ((List Unit × List ℕ) ×
        (List Unit ×
          List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ))))
      Raw_finiteNetworkFlagRawCompactBLPProgram Compact := by
  let baseWord : Program _ _ Raw_finiteNetworkFlagRawCompactBLPProgram Prefix :=
    finiteNetworkFlagRawCompactBLPPrefixProgram
  let vertexOccurrences : Program _ _ Raw_finiteNetworkFlagRawCompactBLPProgram VOcc :=
    (projectFirst VOcc (listBitEncoding U_finiteNetworkFlagRawCompactBLPProgram)).comp baseWord
  let labels : Program _ _ Raw_finiteNetworkFlagRawCompactBLPProgram (listBitEncoding U_finiteNetworkFlagRawCompactBLPProgram) :=
    (projectSecond VOcc (listBitEncoding U_finiteNetworkFlagRawCompactBLPProgram)).comp baseWord
  let wireRows : Program _ _ Raw_finiteNetworkFlagRawCompactBLPProgram LWireRow :=
    finiteNetworkFlagRawBLPWireRowsProgram
  exact vertexOccurrences.fanout (labels.fanout wireRows)

/-- The compact program computes the compact table of the input. -/
@[simp] theorem finiteNetworkFlagRawCompactBLPProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawCompactBLPProgram.run input =
      ((List.replicate input.1.vertexCount (),
          input.2.2.map Prod.fst),
        (input.2.1,
          finiteNetworkFlagRawBLPWireRowsProgram.run input)) := by
  simp [finiteNetworkFlagRawCompactBLPProgram]

end SymPlGH.Bridge
