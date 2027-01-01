module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationFiniteQuery
public import SymPlGH.Encoding.Subtype
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Structured machines for checked CSP purification

Well-formedness proofs are erased by the encoding. Thus the
raw query-list machine has exactly the bytes of the checked query list.
The recovery machine only reads the raw code and answer frames.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ}

/-- A checked CSP code uses precisely its raw-code bits. -/
noncomputable def checkedRawCSPBitEncoding
    {K : Type*} (L : WeightedLanguage K d) :
    BitEncoding (CheckedRawCSP L) :=
  BitEncoding.restrict CSP.RawInstance.complexityBitEncoding
    (fun code => code.WellFormed L.toIndexedArityFamily)

/-- The raw power-query generator, transported to checked inputs and
checked target queries without changing its encoded bytes. -/
noncomputable def checkedRawCSPPowerQueriesProgram
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) :
    Program (CheckedRawCSP L)
      (List (CheckedRawCSP (L.mapValues pure)))
      (checkedRawCSPBitEncoding L)
      (listBitEncoding
        (checkedRawCSPBitEncoding (L.mapValues pure))) := by
  let raw := CSP.RawInstance.exactCandidatePowerQueriesProgram
    P L pure
  let sourceEncoding := checkedRawCSPBitEncoding L
  let targetEncoding :=
    checkedRawCSPBitEncoding (L.mapValues pure)
  have hpoly : PolytimeComputable sourceEncoding
      (listBitEncoding targetEncoding)
      (checkedRawCSPPowerQueries P L pure) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : CheckedRawCSP L => input.val)
      (function := checkedRawCSPPowerQueries P L pure)
      (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rw [← checkedRawCSPPowerQueries_raw P L pure input]
      exact listBitEncoding_encode_map_of_encode_eq
        targetEncoding CSP.RawInstance.complexityBitEncoding
        Subtype.val (fun _ => rfl)
        (checkedRawCSPPowerQueries P L pure input)
  exact Program.ofPolytime sourceEncoding
    (listBitEncoding targetEncoding)
    (checkedRawCSPPowerQueries P L pure) hpoly

/-- Running `checkedRawCSPPowerQueriesProgram` on `input` returns `checkedRawCSPPowerQueries P L
    pure input`. -/
@[simp] theorem checkedRawCSPPowerQueriesProgram_run
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) (input : CheckedRawCSP L) :
    (checkedRawCSPPowerQueriesProgram P L pure).run input =
      checkedRawCSPPowerQueries P L pure input :=
  rfl

/-- A checked source code and framed target answers are processed by
the complete raw recovery transcript, with no byte change. -/
noncomputable def checkedRawCSPRecoveryProgram
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (pure : P.K → P.K) :
    Program (CheckedRawCSP L × List P.K) P.K
      (prodBitEncoding
        (checkedRawCSPBitEncoding L)
        (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) := by
  let raw := CSP.RawInstance.exactPurifiedRecoveryTranscriptProgram
    P L pure
  let sourceEncoding := checkedRawCSPBitEncoding L
  let answerEncoding := listBitEncoding (valueBitEncoding P)
  have hpoly : PolytimeComputable
      (prodBitEncoding sourceEncoding answerEncoding)
      (valueBitEncoding P)
      (fun input : CheckedRawCSP L × List P.K =>
        raw.run (input.1.val, input.2)) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : CheckedRawCSP L × List P.K =>
        (input.1.val, input.2))
      (function := fun input : CheckedRawCSP L × List P.K =>
        raw.run (input.1.val, input.2))
      (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rfl
  exact Program.ofPolytime
    (prodBitEncoding sourceEncoding answerEncoding)
    (valueBitEncoding P)
    (fun input : CheckedRawCSP L × List P.K =>
      raw.run (input.1.val, input.2)) hpoly

/-- Running `checkedRawCSPRecoveryProgram` on `(input, answers)` returns
    `(CSP.RawInstance.exactPurifiedRecoveryTranscriptProgram P L pure).run (input.val, answers)`. -/
@[simp] theorem checkedRawCSPRecoveryProgram_run
    (P : Presentation d) (L : WeightedLanguage P.K d)
    (pure : P.K → P.K)
    (input : CheckedRawCSP L) (answers : List P.K) :
    (checkedRawCSPRecoveryProgram P L pure).run
        (input, answers) =
      (CSP.RawInstance.exactPurifiedRecoveryTranscriptProgram
        P L pure).run (input.val, answers) :=
  rfl

end SymPlGH.Problem
