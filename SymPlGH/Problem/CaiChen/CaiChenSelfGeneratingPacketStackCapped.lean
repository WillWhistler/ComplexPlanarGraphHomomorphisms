module

public import SymPlGH.Problem.CaiChen.CaiChenSelfGeneratingPacketStackFold
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Capped physical host for a self-generating packet stack

A fixed step reads the current checked CSP and packet stack. The
generic capped threaded host gives an unconditional polynomial-time
program for arbitrary runtime marker lists. On a source-paid run,
the original checked CSP bounds every prefix and disables resets.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev StackState
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  CheckedRawCSP L × OriginalMarginalPacketStack P L

noncomputable abbrev stackStateEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L)
    (originalMarginalPacketStackEncoding P L)

private theorem unitList_eq_replicate
    (markers : List Unit) :
    markers = List.replicate markers.length () := by
  induction markers with
  | nil => rfl
  | cons marker rest ih =>
      cases marker
      simpa only [List.length_cons, List.replicate_succ]
        using congrArg (List.cons ()) ih

/-- Every ordinary fold prefix retains the original checked CSP. -/
theorem selfGeneratingPacketStackFold_input
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (next : Program
      (CheckedRawCSP L × OriginalMarginalPacketStack P L)
      (OriginalMarginalPacketStack P L)
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        (originalMarginalPacketStackEncoding P L))
      (originalMarginalPacketStackEncoding P L))
    (input : CheckedRawCSP L)
    (initial : OriginalMarginalPacketStack P L)
    (markers : List Unit) :
    (foldWords
      (selfGeneratingPacketStackStepProgram P L next).run
      ((input, initial), markers)).1 = input := by
  induction markers generalizing initial with
  | nil => rfl
  | cons marker rest ih =>
      cases marker
      simpa only [foldWords, List.foldl_cons,
        selfGeneratingPacketStackStepProgram_run]
        using ih (next.run (input, initial))

/-- Direct state-word allowance from the original checked CSP and
its completed-record stack budget. -/
noncomputable def selfGeneratingPacketStackStateBudget
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (sourceBits : ℕ) : ℕ :=
  2 * sourceBits + 1 +
    uniformSourcePaidPacketStackBitBudget P L sourceBits

/-- One fixed capped threaded program for the self-generating
stack step. The fallback state is used only after an oversized
intermediate word. -/
noncomputable def selfGeneratingPacketStackCappedFold
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (next : Program
      (StackState P L) (OriginalMarginalPacketStack P L)
      (stackStateEncoding P L)
      (originalMarginalPacketStackEncoding P L))
    (reset : StackState P L) :
    Program ((ℕ × StackState P L) × List Unit)
      (ℕ × StackState P L)
      (inputEncoding
        (cappedThreadStateEncoding (stackStateEncoding P L))
        unitBitEncoding)
      (cappedThreadStateEncoding
        (stackStateEncoding P L)) :=
  cappedThreadFold (stackStateEncoding P L)
    unitBitEncoding
    (selfGeneratingPacketStackStepProgram P L next) reset

end SymPlGH.Problem.CaiChen
