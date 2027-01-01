module

public import SymPlGH.Bridge.Compact.CompactCandidateWithUnaryCapProgram
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# A costed cap from the complete supplied candidate packet

The source packet is an explicit, canonically encoded input to this
machine. For an intended application it must include every variable
resource used to bound the compact prefix, including degree and any
generator/action-table metadata that varies with the problem. The
raw accepted state, candidate label, and candidate feature row are
also included in the measured input word. This module prints a unary
monomial cap from that complete word, then executes the total capped
one-candidate machine.

The exactness theorem retains the mathematical domination premise
for actual witnessed prefixes. It does not assert that a particular
choice of constants dominates the compact builder's height budget.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- A source together with a candidate feature input. -/
abbrev RawCompactSourceCandidateInput (Source A K : Type) :=
  Source × RawCompactCandidateFeatureInput A K

/-- The bit encoding of `RawCompactSourceCandidateInput Source A K`. -/
noncomputable def rawCompactSourceCandidateInputEncoding
    {Source A K : Type} (sourceEncoding : BitEncoding Source)
    (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (RawCompactSourceCandidateInput Source A K) :=
  prodBitEncoding sourceEncoding
    (rawCompactCandidateFeatureInputEncoding aEncoding
      fieldEncoding)

/-- Source-sized standard-TM2 cap construction followed by the
complete capped one-candidate machine. The source packet is part of
the measured public word, not a hidden oracle parameter. -/
noncomputable def rawCompactCandidateWithSourceCapProgram
    {d : ℕ} (P : Presentation d)
    {Source A : Type}
    [DecidableEq A] [BEq A] [LawfulBEq A]
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    (sourceEncoding : BitEncoding Source)
    (aEncoding : BitEncoding A)
    (boundConstant exponent : ℕ) :
    Program (RawCompactSourceCandidateInput Source A P.K)
      (RawCompactAcceptedState A P.K ×
        RawCompactTranscriptEntry A P.K)
      (rawCompactSourceCandidateInputEncoding
        sourceEncoding aEncoding P.bitEncoding)
      (prodBitEncoding
        (rawCompactAcceptedStateEncoding aEncoding P.bitEncoding)
        (rawCompactTranscriptEntryEncoding aEncoding
          P.bitEncoding)) := by
  let Tail := rawCompactCandidateFeatureInputEncoding
    aEncoding P.bitEncoding
  let Input := rawCompactSourceCandidateInputEncoding
    sourceEncoding aEncoding P.bitEncoding
  let cap : Program _ _ Input unaryNatBitEncoding :=
    physicalMonomialBudget Input boundConstant exponent
  let candidate : Program _ _ Input Tail :=
    projectSecond sourceEncoding Tail
  exact (rawCompactCandidateWithUnaryCapProgram P aEncoding).comp
    (cap.fanout candidate)

/-- The candidate program with a source cap computes the capped candidate. -/
@[simp] theorem rawCompactCandidateWithSourceCapProgram_run
    {d : ℕ} (P : Presentation d)
    {Source A : Type}
    [DecidableEq A] [BEq A] [LawfulBEq A]
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    (sourceEncoding : BitEncoding Source)
    (aEncoding : BitEncoding A)
    (boundConstant exponent : ℕ)
    (source : Source)
    (candidateInput : RawCompactCandidateFeatureInput A P.K) :
    let Input := rawCompactSourceCandidateInputEncoding
      sourceEncoding aEncoding P.bitEncoding
    (rawCompactCandidateWithSourceCapProgram P sourceEncoding
      aEncoding boundConstant exponent).run
        (source, candidateInput) =
      (rawCompactCandidateWithUnaryCapProgram P aEncoding).run
        (boundConstant *
          (Input.size (source, candidateInput) + 1) ^ exponent,
         candidateInput) := by
  change (rawCompactCandidateWithUnaryCapProgram P aEncoding).run
      ((physicalMonomialBudget
        (rawCompactSourceCandidateInputEncoding sourceEncoding
          aEncoding P.bitEncoding)
        boundConstant exponent).run (source, candidateInput),
       candidateInput) = _
  rw [physicalMonomialBudget_run]

end SymPlGH.Bridge
