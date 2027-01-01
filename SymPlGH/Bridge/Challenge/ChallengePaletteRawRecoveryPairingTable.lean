module

public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryCanonicalEdgeOrder
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Reading the pairing table from raw-backed shape bytes

The raw shape's pairing table is field five of its nested list of fields
(zero-based). A fixed framed-list selection projects that physical field.
Exact byte equalities transport the same standard TM2 to typed shapes and
labelled numeric codes.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram

/-- Select the pairing row of an unchecked raw shape record. -/
noncomputable def rawPairingTableProgram :
    Program RawShapeCode (List ℕ)
      RawShapeCode.bitEncoding (listBitEncoding natBitEncoding) where
  run := RawShapeCode.pairing
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := RawShapeCode.serialise)
      (function := RawShapeCode.pairing)
      (fun _ => rfl)
      (fun code => by
        change (listBitEncoding natBitEncoding).encode
          ((selectFramedListGetD (listBitEncoding natBitEncoding) []).run
            (5, code.serialise)) =
          (listBitEncoding natBitEncoding).encode code.pairing
        rw [selectFramedListGetD_run]
        simp [RawShapeCode.serialise])
      ((selectFramedListGetD (listBitEncoding natBitEncoding) []).comp
        ((constant
          (listBitEncoding (listBitEncoding natBitEncoding))
          natBitEncoding 5).fanout
          (Program.identity
            (listBitEncoding (listBitEncoding natBitEncoding))))).outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := RawShapeCode.serialise)
      (function := RawShapeCode.pairing)
      (fun _ => rfl)
      (fun code => by
        change (listBitEncoding natBitEncoding).encode
          ((selectFramedListGetD (listBitEncoding natBitEncoding) []).run
            (5, code.serialise)) =
          (listBitEncoding natBitEncoding).encode code.pairing
        rw [selectFramedListGetD_run]
        simp [RawShapeCode.serialise])
      ((selectFramedListGetD (listBitEncoding natBitEncoding) []).comp
        ((constant
          (listBitEncoding (listBitEncoding natBitEncoding))
          natBitEncoding 5).fanout
          (Program.identity
            (listBitEncoding (listBitEncoding natBitEncoding))))).polytime

/-- Read the same row from a typed shape's raw-backed encoding. -/
noncomputable def shapePairingTableProgram :
    Program ShapeCode (List ℕ)
      ShapeCode.rawBackedBitEncoding
      (listBitEncoding natBitEncoding) where
  run := fun code => (RawShapeCode.ofShapeCode code).pairing
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := RawShapeCode.ofShapeCode)
      (function := fun code : ShapeCode =>
        (RawShapeCode.ofShapeCode code).pairing)
      (fun _ => rfl) (fun _ => rfl)
      rawPairingTableProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := RawShapeCode.ofShapeCode)
      (function := fun code : ShapeCode =>
        (RawShapeCode.ofShapeCode code).pairing)
      (fun _ => rfl) (fun _ => rfl)
      rawPairingTableProgram.polytime

/-- Pairing values in the labelled shape's physical raw table. -/
def labelledPairingTable
    (code : LabelledCode (fun _ => Bool × ℕ)) : List ℕ :=
  (RawShapeCode.ofShapeCode code.shape).pairing

noncomputable def flatPairingTableProgram :
    Program (ShapeCode × List (Bool × ℕ)) (List ℕ)
      (LabelledCode.flatEncoding recoveryLabelEncoding)
      (listBitEncoding natBitEncoding) :=
  shapePairingTableProgram.comp
    (projectFirst ShapeCode.rawBackedBitEncoding
      (listBitEncoding recoveryLabelEncoding))

/-- Project the pairing table from exact raw-backed labelled-code bytes. -/
noncomputable def labelledPairingTableProgram :
    Program (LabelledCode (fun _ => Bool × ℕ)) (List ℕ)
      closedLabelledRawBackedBitEncoding
      (listBitEncoding natBitEncoding) where
  run := labelledPairingTable
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := LabelledCode.flat (Bool × ℕ))
      (function := labelledPairingTable)
      (fun code =>
        LabelledCode.rawBacked_encode_eq_flat recoveryLabelEncoding code)
      (fun _ => rfl)
      flatPairingTableProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := LabelledCode.flat (Bool × ℕ))
      (function := labelledPairingTable)
      (fun code =>
        LabelledCode.rawBacked_encode_eq_flat recoveryLabelEncoding code)
      (fun _ => rfl)
      flatPairingTableProgram.polytime

end SymPlGH.Bridge
