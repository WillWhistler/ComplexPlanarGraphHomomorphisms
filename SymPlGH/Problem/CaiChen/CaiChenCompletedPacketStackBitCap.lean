module

public import SymPlGH.Problem.CaiChen.CaiChenLowerPhysicalSourceBitCap
public import SymPlGH.Problem.CaiChen.CaiChenValidPacketAppend

/-!
# Original-source envelope for the physical packet stack

One completed record has a direct source-relative budget under its
checked class, ray-table and ambient-frame hypotheses. This module
states the exact per-record invariant consumed by the whole framed
stack bound. It does not infer that invariant from stack validity.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The record budget supplied by the checked one-split byte theorem,
with the source-built ray table and ambient-frame allowances. -/
noncomputable def completedPacketRecordSourceBudget
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (sourceBits : ℕ) : ℕ :=
  completedPhysicalPacketRecordBitBudget P L sourceBits
    (adaptiveRegistryBitBudget d
      (originalMarginalFieldSourceBitBudget P L sourceBits))
    (expandedAmbientFrameRowBudget d sourceBits)

/-- A physical packet stack with at most `countBound` records of at
most `recordBound` bits has the corresponding framed-list size. -/
theorem originalMarginalPacketStack_size_le
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (stack : OriginalMarginalPacketStack P L)
    (countBound recordBound : ℕ)
    (hcount : stack.length ≤ countBound)
    (hrecord : ∀ record ∈ stack,
      (originalMarginalPacketRecordEncoding P L).size
        record ≤ recordBound) :
    (originalMarginalPacketStackEncoding P L).size stack ≤
      2 * (countBound * (recordBound + 1) + 1) := by
  have hsize := listBitEncoding_size_le
    (originalMarginalPacketRecordEncoding P L)
      stack recordBound hrecord
  change (listBitEncoding
      (originalMarginalPacketRecordEncoding P L)).size
        stack ≤
      2 * (countBound * (recordBound + 1) + 1)
  exact hsize.trans (by gcongr)

/-- If every stored completed record satisfies the same checked
one-split source budget, the whole stack is polynomially bounded in
the original CSP's encoded size. The per-record hypothesis remains
an explicit stack invariant. -/
theorem originalMarginalPacketStack_size_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (hdepth : stack.length ≤ input.val.variableCount)
    (hrecord : ∀ record ∈ stack,
      (originalMarginalPacketRecordEncoding P L).size
        record ≤ completedPacketRecordSourceBudget P L
          ((checkedRawCSPBitEncoding L).size input)) :
    let S := (checkedRawCSPBitEncoding L).size input
    (originalMarginalPacketStackEncoding P L).size stack ≤
      2 * (S * (completedPacketRecordSourceBudget P L S +
        1) + 1) := by
  let S := (checkedRawCSPBitEncoding L).size input
  have hvars : input.val.variableCount ≤ S := by
    have hraw :=
      input.val.variableCount_le_complexityBitEncoding_size
    change input.val.variableCount ≤ S
    exact hraw
  exact originalMarginalPacketStack_size_le P L stack
    S (completedPacketRecordSourceBudget P L S)
      (hdepth.trans hvars) hrecord

end SymPlGH.Problem.CaiChen
