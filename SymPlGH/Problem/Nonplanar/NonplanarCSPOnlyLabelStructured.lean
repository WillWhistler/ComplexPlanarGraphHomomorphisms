module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPOnlyLabelFiniteQuery
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Costed checked-code reduction for one CSP table change

Well-formedness proofs are erased by the checked-code encoding. The
raw selective query printer and the complete recovery transcript thus
serve as standard-TM2 programs on the checked source and target types.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {d : ℕ}


/-- Costed checked selective query printer from the changed language
to the original fixed language. -/
noncomputable def checkedRawCSPOnlyLabelPowerQueriesProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount)
    (change : P.K → P.K) :
    Program (CheckedRawCSP (L.changeLabel chosen change))
      (List (CheckedRawCSP L))
      (checkedRawCSPBitEncoding (L.changeLabel chosen change))
      (listBitEncoding (checkedRawCSPBitEncoding L)) := by
  let raw := CSP.RawInstance.onlyLabelPowerQueriesProgram
    P L chosen
  let sourceEncoding :=
    checkedRawCSPBitEncoding (L.changeLabel chosen change)
  let targetEncoding := checkedRawCSPBitEncoding L
  let queries : CheckedRawCSP (L.changeLabel chosen change) →
      List (CheckedRawCSP L) := fun input =>
    checkedRawCSPOnlyLabelPowerQueries P L chosen
      ⟨input.val, input.property⟩
  have hpoly : PolytimeComputable sourceEncoding
      (listBitEncoding targetEncoding) queries := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input :
        CheckedRawCSP (L.changeLabel chosen change) => input.val)
      (function := queries)
      (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rw [← checkedRawCSPOnlyLabelPowerQueries_raw
        P L chosen ⟨input.val, input.property⟩]
      exact listBitEncoding_encode_map_of_encode_eq
        targetEncoding CSP.RawInstance.complexityBitEncoding
        Subtype.val (fun _ => rfl)
        (queries input)
  exact Program.ofPolytime sourceEncoding
    (listBitEncoding targetEncoding) queries hpoly

/-- Running `checkedRawCSPOnlyLabelPowerQueriesProgram` on `input` returns
    `checkedRawCSPOnlyLabelPowerQueries P L chosen ⟨input.val, input.property⟩`. -/
@[simp] theorem checkedRawCSPOnlyLabelPowerQueriesProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount)
    (change : P.K → P.K)
    (input : CheckedRawCSP (L.changeLabel chosen change)) :
    (checkedRawCSPOnlyLabelPowerQueriesProgram
      P L chosen change).run input =
      checkedRawCSPOnlyLabelPowerQueries P L chosen
        ⟨input.val, input.property⟩ := rfl

/-- The source code and framed answers are processed by the raw
recovery transcript under the same checked-code bytes. -/
noncomputable def checkedRawCSPOnlyLabelRecoveryProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount)
    (change : P.K → P.K) :
    Program
      (CheckedRawCSP (L.changeLabel chosen change) × List P.K)
      P.K
      (prodBitEncoding
        (checkedRawCSPBitEncoding (L.changeLabel chosen change))
        (listBitEncoding (valueBitEncoding P)))
      (valueBitEncoding P) := by
  let raw := CSP.RawInstance.onlyLabelChangeRecoveryTranscriptProgram
    P L chosen change
  let sourceEncoding :=
    checkedRawCSPBitEncoding (L.changeLabel chosen change)
  let answerEncoding := listBitEncoding (valueBitEncoding P)
  have hpoly : PolytimeComputable
      (prodBitEncoding sourceEncoding answerEncoding)
      (valueBitEncoding P)
      (fun input :
        CheckedRawCSP (L.changeLabel chosen change) × List P.K =>
          raw.run (input.1.val, input.2)) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input :
        CheckedRawCSP (L.changeLabel chosen change) × List P.K =>
          (input.1.val, input.2))
      (function := fun input :
        CheckedRawCSP (L.changeLabel chosen change) × List P.K =>
          raw.run (input.1.val, input.2))
      (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rfl
  exact Program.ofPolytime
    (prodBitEncoding sourceEncoding answerEncoding)
    (valueBitEncoding P)
    (fun input :
      CheckedRawCSP (L.changeLabel chosen change) × List P.K =>
        raw.run (input.1.val, input.2)) hpoly

/-- The checked single-label recovery program runs the raw recovery transcript program on the
    underlying code. -/
@[simp] theorem checkedRawCSPOnlyLabelRecoveryProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (chosen : Fin L.signatureCount)
    (change : P.K → P.K)
    (input : CheckedRawCSP (L.changeLabel chosen change))
    (answers : List P.K) :
    (checkedRawCSPOnlyLabelRecoveryProgram
      P L chosen change).run (input, answers) =
      (CSP.RawInstance.onlyLabelChangeRecoveryTranscriptProgram
        P L chosen change).run (input.val, answers) := by
  unfold checkedRawCSPOnlyLabelRecoveryProgram
  rw [Program.ofPolytime_run]

end SymPlGH.Problem
