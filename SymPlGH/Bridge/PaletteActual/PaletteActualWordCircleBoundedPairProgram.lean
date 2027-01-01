module

public import SymPlGH.Bridge.PaletteActual.PaletteActualWordCircleFactor
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Generic source-paid circle bound attachment

An already printed labelled actual word and a separately printed unary
circle budget are paired, then a proved bound is attached with no
additional output bytes. Keeping both input programs abstract avoids
normalizing a large concrete physical word compiler in each client.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Add a proof-erased circle bound to any two programs with a common
source encoding. The result is still a standard polynomial-time TM2. -/
noncomputable def circleBoundedActualWordPairProgram
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    {Input : Type} {inputEncoding : BitEncoding Input}
    (word : Program Input
      (LabelledActualWordSource P signatureEncoding)
      inputEncoding
      (labelledActualWordSourceBitEncoding P signatureEncoding))
    (markers : Program Input (List Unit)
      inputEncoding (listBitEncoding unitBitEncoding))
    (hbound : ∀ source,
      (actualWordClosedResult P signatureEncoding
        (word.run source).val.1).val.shape.circles ≤
        (markers.run source).length) :
    Program Input
      (CircleBoundedActualWordSource P signatureEncoding)
      inputEncoding
      (circleBoundedActualWordSourceBitEncoding P
        signatureEncoding) := by
  let raw := word.fanout markers
  exact raw.certifyOutput (by
    intro source
    simpa only [raw, Program.fanout_run] using hbound source)

/-- The circle-bounded pair program writes the word boundary with its circle bound. -/
@[simp] theorem circleBoundedActualWordPairProgram_run_val
    {d : ℕ} (P : Presentation d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    {Input : Type} {inputEncoding : BitEncoding Input}
    (word : Program Input
      (LabelledActualWordSource P signatureEncoding)
      inputEncoding
      (labelledActualWordSourceBitEncoding P signatureEncoding))
    (markers : Program Input (List Unit)
      inputEncoding (listBitEncoding unitBitEncoding))
    (hbound : ∀ source,
      (actualWordClosedResult P signatureEncoding
        (word.run source).val.1).val.shape.circles ≤
        (markers.run source).length)
    (source : Input) :
    ((circleBoundedActualWordPairProgram P signatureEncoding
      word markers hbound).run source).val =
        (word.run source, markers.run source) := by
  rfl

end SymPlGH.Bridge
