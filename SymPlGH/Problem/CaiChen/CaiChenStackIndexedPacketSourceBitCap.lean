module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarRuntimeByteInvariant

/-!
# Original-source word cap for the indexed packet selector

The packet stack has a direct original-CSP byte envelope. Its
selected index and finite-domain prefix have source-paid encodings.
A single fixed indexed-selector output-size bound then pays for the
complete optional packet word.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

private theorem natBitEncoding_size_le_self
    (value : ℕ) : natBitEncoding.size value ≤ value := by
  induction value with
  | zero =>
      rw [natBitEncoding_size_eq_natSize]
      decide
  | succ value ih =>
      have h := natBitEncoding_size_succ_le value
      omega

/-- Direct allowance for the stack, index, and prefix fields of a
single indexed packet query. -/
def stackIndexedPacketRowSourceBitBudget
    (d sourceBits stackBound : ℕ) : ℕ :=
  2 * stackBound + 2 * sourceBits +
    2 * (sourceBits * (finBitEncodingUniformBound d + 1) + 1) + 2

/-- The packet row context is bounded by its source budget. -/
theorem stackIndexedPacketRowContext_size_le
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (stack : OriginalMarginalPacketStack P L)
    (index : ℕ) (pre : List (Fin d))
    (sourceBits stackBound : ℕ)
    (hstack : (originalMarginalPacketStackEncoding P L).size
      stack ≤ stackBound)
    (hindex : index ≤ sourceBits)
    (hpre : pre.length ≤ sourceBits) :
    (stackIndexedPacketRowContextEncoding P L).size
      (stack, (index, pre)) ≤
        stackIndexedPacketRowSourceBitBudget d sourceBits
          stackBound := by
  have hindexBits : natBitEncoding.size index ≤
      sourceBits :=
    (natBitEncoding_size_le_self index).trans hindex
  have hpreBits :
      (listBitEncoding (finBitEncoding d)).size pre ≤
        2 * (sourceBits *
          (finBitEncodingUniformBound d + 1) + 1) :=
    (finListBitEncoding_size_le_uniformBound d pre).trans
      (by gcongr)
  simp only [stackIndexedPacketRowContextEncoding,
    prodBitEncoding_size]
  unfold stackIndexedPacketRowSourceBitBudget
  omega

/-- The completed record invariant pays for the entire indexed
query word in original-CSP bits. -/
theorem stackIndexedPacketRowContext_size_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (index : ℕ) (pre : List (Fin d))
    (hdepth : stack.length ≤ input.val.variableCount)
    (hrecord : ∀ record ∈ stack,
      (originalMarginalPacketRecordEncoding P L).size
        record ≤ completedPacketRecordSourceBudget P L
          ((checkedRawCSPBitEncoding L).size input))
    (hindex : index ≤ input.val.variableCount)
    (hpre : pre.length ≤ input.val.variableCount) :
    let S := (checkedRawCSPBitEncoding L).size input
    let stackBound := 2 * (S *
      (completedPacketRecordSourceBudget P L S + 1) + 1)
    (stackIndexedPacketRowContextEncoding P L).size
      (stack, (index, pre)) ≤
        stackIndexedPacketRowSourceBitBudget d S
          stackBound := by
  let S := (checkedRawCSPBitEncoding L).size input
  let stackBound := 2 * (S *
    (completedPacketRecordSourceBudget P L S + 1) + 1)
  have hstack := originalMarginalPacketStack_size_le_source
    P L input stack hdepth hrecord
  have hvars : input.val.variableCount ≤ S := by
    have hraw :=
      input.val.variableCount_le_complexityBitEncoding_size
    change input.val.variableCount ≤ S
    exact hraw
  exact stackIndexedPacketRowContext_size_le P L stack
    index pre S stackBound hstack (hindex.trans hvars)
      (hpre.trans hvars)

/-- The fixed indexed selector has one output-size polynomial in
the original source word. This applies to both absent and present
packets, without a physical-family certificate. -/
theorem stackIndexedNormalizedPacket_originalSourceSize
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    ∃ constant exponent : ℕ,
      ∀ (input : CheckedRawCSP L)
        (stack : OriginalMarginalPacketStack P L)
        (index : ℕ) (pre : List (Fin d)),
      stack.length ≤ input.val.variableCount →
      (∀ record ∈ stack,
        (originalMarginalPacketRecordEncoding P L).size
          record ≤ completedPacketRecordSourceBudget P L
            ((checkedRawCSPBitEncoding L).size input)) →
      index ≤ input.val.variableCount →
      pre.length ≤ input.val.variableCount →
      let S := (checkedRawCSPBitEncoding L).size input
      let stackBound := 2 * (S *
        (completedPacketRecordSourceBudget P L S + 1) + 1)
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding))).size
            ((stackIndexedNormalizedPacketProgram P L
              fallback operation).run
                (stack, (index, pre))) ≤
        constant *
          (stackIndexedPacketRowSourceBitBudget d S
            stackBound + 1) ^ exponent := by
  obtain ⟨constant, exponent, houtput⟩ :=
    (stackIndexedNormalizedPacketProgram P L fallback
      operation).outputSize
  refine ⟨constant, exponent, ?_⟩
  intro input stack index pre hdepth hrecord hindex hpre
  have hword := stackIndexedPacketRowContext_size_le_source
    P L input stack index pre hdepth hrecord hindex hpre
  have hpower := Nat.pow_le_pow_left
    (Nat.add_le_add_right hword 1) exponent
  exact (houtput (stack, (index, pre))).trans
    (Nat.mul_le_mul_left constant hpower)

/-- The indexed selector's source-paid allowance after substituting
the completed packet-stack envelope. -/
noncomputable def indexedPacketOriginalSourceBudget
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (constant exponent sourceBits : ℕ) : ℕ :=
  constant *
    (stackIndexedPacketRowSourceBitBudget d sourceBits
      (2 * (sourceBits *
        (completedPacketRecordSourceBudget P L sourceBits +
          1) + 1)) + 1) ^ exponent

/-- At a balanced scalar call, the actual indexed packet word has
one uniform original-CSP cap. The call's index and extended prefix
are paid by its count equation. -/
theorem stackIndexedNormalizedPacket_reachedSourceSize
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    ∃ constant exponent : ℕ,
      ∀ (input : CheckedRawCSP L)
        (stack : OriginalMarginalPacketStack P L)
        (level : ℕ) (pre : List (Fin d))
        (colour : Fin d),
      stack.length ≤ input.val.variableCount →
      (∀ record ∈ stack,
        (originalMarginalPacketRecordEncoding P L).size
          record ≤ completedPacketRecordSourceBudget P L
            ((checkedRawCSPBitEncoding L).size input)) →
      (pre.length + 1) + level =
        input.val.variableCount →
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding))).size
            ((stackIndexedNormalizedPacketProgram P L
              fallback operation).run
                (stack, (level - 1,
                  pre ++ [colour]))) ≤
        indexedPacketOriginalSourceBudget P L constant
          exponent ((checkedRawCSPBitEncoding L).size
            input) := by
  obtain ⟨constant, exponent, houtput⟩ :=
    stackIndexedNormalizedPacket_originalSourceSize
      P L fallback operation
  refine ⟨constant, exponent, ?_⟩
  intro input stack level pre colour hdepth hrecord
    hcount
  have hindex : level - 1 ≤ input.val.variableCount := by
    omega
  have hpre : (pre ++ [colour]).length ≤
      input.val.variableCount := by
    simp only [List.length_append, List.length_singleton]
    omega
  exact houtput input stack (level - 1)
    (pre ++ [colour]) hdepth hrecord hindex hpre

/-- Every present selected packet at a balanced call satisfies the
same source-paid bound. -/
theorem stackIndexedNormalizedPacket_reachedPresentSourceSize
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    ∃ constant exponent : ℕ,
      ∀ (input : CheckedRawCSP L)
        (stack : OriginalMarginalPacketStack P L)
        (level : ℕ) (pre : List (Fin d))
        (colour pivot : Fin d) (vector : List P.K),
      stack.length ≤ input.val.variableCount →
      (∀ record ∈ stack,
        (originalMarginalPacketRecordEncoding P L).size
          record ≤ completedPacketRecordSourceBudget P L
            ((checkedRawCSPBitEncoding L).size input)) →
      (pre.length + 1) + level =
        input.val.variableCount →
      (stackIndexedNormalizedPacketProgram P L fallback
        operation).run
          (stack, (level - 1, pre ++ [colour])) =
            some (pivot, vector) →
      (optionBitEncoding
        (prodBitEncoding (finBitEncoding d)
          (listBitEncoding P.bitEncoding))).size
            (some (pivot, vector)) ≤
        indexedPacketOriginalSourceBudget P L constant
          exponent ((checkedRawCSPBitEncoding L).size
            input) := by
  obtain ⟨constant, exponent, hword⟩ :=
    stackIndexedNormalizedPacket_reachedSourceSize
      P L fallback operation
  refine ⟨constant, exponent, ?_⟩
  intro input stack level pre colour pivot vector
    hdepth hrecord hcount hselected
  rw [← hselected]
  exact hword input stack level pre colour hdepth
    hrecord hcount

end SymPlGH.Problem.CaiChen
