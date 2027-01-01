module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctChosenFold

/-!
# Source-paid terminal palette label bytes

The official closed-code writer consumes a single byte string whose
contents are the framed vertex-label row. The typed whole-label row
already has exactly this encoding, so the standard TM2 can copy its
output word byte-for-byte.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- A standard TM2 copying the encoding of a typed value as a Boolean
word. This changes the output type, not the physical output bits. -/
noncomputable def encodedWordProgram
    {α : Type} (encoding : BitEncoding α) :
    Program α (List Bool) encoding bitstringEncoding where
  run value := encoding.encode value
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := encoding.encode)
      (function := encoding.encode)
      (raw := (Program.identity bitstringEncoding).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := encoding.encode)
      (function := encoding.encode)
      (raw := (Program.identity bitstringEncoding).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The polynomial-time program sending `source` to `(listBitEncoding bitstringEncoding).encode
    ((R.distinctWholeLabelWordsProgram).run source)`. -/
noncomputable def FixedActualCSPRoutingResources.distinctWholeLabelBytesProgram
    {palette : Palette F d} {L : Problem.WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L) :
    Program (PublicDistinctInstanceInput L) (List Bool)
      (publicDistinctInstanceInputBitEncoding L)
      bitstringEncoding :=
  (encodedWordProgram (listBitEncoding bitstringEncoding)).comp
    R.distinctWholeLabelWordsProgram

/-- The label bytes program encodes the label words of the distinct source. -/
@[simp] theorem FixedActualCSPRoutingResources.distinctWholeLabelBytesProgram_run
    {palette : Palette F d} {L : Problem.WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (source : PublicDistinctInstanceInput L) :
    (R.distinctWholeLabelBytesProgram).run source =
      (listBitEncoding bitstringEncoding).encode
        ((R.distinctWholeLabelWordsProgram).run source) := rfl

end SymPlGH.Bridge
