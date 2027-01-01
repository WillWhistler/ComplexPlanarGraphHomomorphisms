module

public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Encoding.Basic

/-!
# Polynomial-time sum of a framed natural list

The finite binary-addition TM2 is folded over the physically framed
entries. The proof bounds every prefix accumulator by the sum of the
input bit lengths, so no binary count is expanded without input.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

private theorem naturalFold_size_le
    (initial : ℕ) (entries : List ℕ) :
    natBitEncoding.size
        (entries.foldl (fun state entry => state + entry) initial) ≤
      natBitEncoding.size initial +
        listEncodingTokenCount natBitEncoding entries := by
  induction entries generalizing initial with
  | nil => simp [listEncodingTokenCount]
  | cons entry entries ih =>
      have hstep := natBitEncoding_size_add_le initial entry
      have htail := ih (initial + entry)
      simp only [List.foldl_cons, listEncodingTokenCount] at ⊢
      omega

private theorem tokenCount_prefix_le
    (consumed remaining : List ℕ) :
    listEncodingTokenCount natBitEncoding consumed ≤
      listEncodingTokenCount natBitEncoding
        (consumed ++ remaining) := by
  induction consumed with
  | nil =>
      cases remaining <;>
        simp [listEncodingTokenCount];
        omega
  | cons entry consumed ih =>
      simp only [List.cons_append, listEncodingTokenCount]
      omega

/-- Every prefix accumulator fits in the complete input word. -/
theorem naturalSumStep_prefixBound :
    IntermediateStateSizeBound
      natBitEncoding natBitEncoding
      (fun input : ℕ × ℕ => input.1 + input.2)
      (monomialMajorant 2 1) := by
  intro initial entries consumed remaining hsplit
  have hsize := naturalFold_size_le initial consumed
  have hprefix := tokenCount_prefix_le consumed remaining
  rw [← hsplit] at hprefix
  simp only [stateAfter,
    monomialMajorant_eval, pow_one,
    inputEncoding, prodBitEncoding_size,
    listBitEncoding_size] at ⊢
  omega

/-- The standard finite TM2 fold for a supplied initial value and
physically framed list of natural summands. -/
noncomputable def naturalSumFoldProgram :
    Program (ℕ × List ℕ) ℕ
      (inputEncoding natBitEncoding natBitEncoding)
      natBitEncoding :=
  threadedListFold natBitEncoding natBitEncoding
    add 2 1 naturalSumStep_prefixBound

theorem naturalFold_eq_add_sum
    (entries : List ℕ) (initial : ℕ) :
    entries.foldl (fun state entry => state + entry) initial =
      initial + entries.sum := by
  induction entries generalizing initial with
  | nil => simp
  | cons entry entries ih =>
      simpa [List.foldl_cons, List.sum_cons,
        add_assoc] using ih (initial + entry)

/-- Total, polynomial-time natural summation over an actual framed
list. -/
noncomputable def naturalListSum :
    Program (List ℕ) ℕ
      (listBitEncoding natBitEncoding)
      natBitEncoding := by
  let E := listBitEncoding natBitEncoding
  let initial := constant E natBitEncoding 0
  let input := initial.fanout (Program.identity E)
  exact (naturalSumFoldProgram.comp input).transport
    List.sum (fun entries => by
      change entries.foldl
        (fun state entry => state + entry) 0 = entries.sum
      simpa using naturalFold_eq_add_sum entries 0)

/-- The program returns the sum of a list of natural numbers. -/
@[simp] theorem naturalListSum_run (entries : List ℕ) :
    naturalListSum.run entries = entries.sum := rfl

end SymPlGH.Complexity.Structured
