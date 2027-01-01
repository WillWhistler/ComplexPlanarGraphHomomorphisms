module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationReverseRecovery
public import SymPlGH.Reduction.StructuredFiniteQuery
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Costed reverse reduction for CSP prime purification

The checked original-language power queries and exact-field recovery
transcript give a standard-TM2 finite-query reduction from a fixed
prime-purified finite language to its original finite language.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {d : ℕ}

/-- Transport the raw recovery transcript to proof-erased checked
source inputs without changing the public words. -/
noncomputable def checkedRawCSPReversePurificationRecoveryProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) :
    Program (CheckedRawCSP (L.mapValues pure) × List P.K) P.K
      (prodBitEncoding
        (checkedRawCSPBitEncoding (L.mapValues pure))
        (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) := by
  let raw :=
    CSP.RawInstance.reversePurificationRecoveryTranscriptProgram
      P L pure
  let sourceEncoding :=
    checkedRawCSPBitEncoding (L.mapValues pure)
  let answerEncoding := listBitEncoding (valueBitEncoding P)
  have hpoly : PolytimeComputable
      (prodBitEncoding sourceEncoding answerEncoding)
      (valueBitEncoding P)
      (fun input : CheckedRawCSP (L.mapValues pure) × List P.K =>
        raw.run (input.1.val, input.2)) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input :
        CheckedRawCSP (L.mapValues pure) × List P.K =>
          (input.1.val, input.2))
      (function := fun input :
        CheckedRawCSP (L.mapValues pure) × List P.K =>
          raw.run (input.1.val, input.2))
      (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rfl
  exact Program.ofPolytime
    (prodBitEncoding sourceEncoding answerEncoding)
    (valueBitEncoding P)
    (fun input : CheckedRawCSP (L.mapValues pure) × List P.K =>
      raw.run (input.1.val, input.2)) hpoly

/-- Running `checkedRawCSPReversePurificationRecoveryProgram` on `(input, answers)` returns
    `(CSP.RawInstance.reversePurificationRecoveryTranscriptProgram P L pure).run (input.val,
    answers)`. -/
@[simp] theorem checkedRawCSPReversePurificationRecoveryProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (input : CheckedRawCSP (L.mapValues pure))
    (answers : List P.K) :
    (checkedRawCSPReversePurificationRecoveryProgram
      P L pure).run (input, answers) =
        (CSP.RawInstance.reversePurificationRecoveryTranscriptProgram
          P L pure).run (input.val, answers) := rfl

end SymPlGH.Problem
