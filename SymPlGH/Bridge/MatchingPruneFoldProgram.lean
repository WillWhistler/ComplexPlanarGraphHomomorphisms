module

public import SymPlGH.Bridge.MatchingPruneStepProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Polynomial-time fold of Pfaffian deletion queries

The state carries one fixed matching request and one Boolean mask.
Each step preserves the request and the physical mask length, so every
intermediate encoded state has exactly the same size as the initial one.
This is the explicit bound required by the standard TM2 fold host.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev MatchingPruneFoldProgram.bitsEncoding :=
  listBitEncoding boolBitEncoding
open MatchingPruneFoldProgram
noncomputable abbrev MatchingPruneFoldProgram.stateEncoding
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :=
  prodBitEncoding
    (validEvenMatchingRequestEncoding P degrees)
    bitsEncoding

private theorem boolListEncoding_size_eq
    (bits : List Bool) :
    bitsEncoding.size bits = 4 * bits.length + 2 := by
  induction bits with
  | nil =>
      simp [bitsEncoding, listBitEncoding_size,
        listEncodingTokenCount]
  | cons bit rest ih =>
      simp only [bitsEncoding, listBitEncoding_size,
        listEncodingTokenCount, boolBitEncoding_size,
        List.length_cons] at ih ⊢
      omega

/-- A prune step keeps the matching request. -/
theorem matchingPruneStep_request
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (state : ValidEvenMatchingRequest P degrees × List Bool)
    (index : ℕ) :
    (matchingPruneStep P degrees state index).1 = state.1 := rfl

/-- A prune step keeps the mask length. -/
theorem matchingPruneStep_length
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (state : ValidEvenMatchingRequest P degrees × List Bool)
    (index : ℕ) :
    (matchingPruneStep P degrees state index).2.length =
      state.2.length := by
  change (if (presentedFieldIsZeroProgram P).run
      ((validEvenMatchingMaskedPfaffianProgram
        P degrees).run
          (state.1, state.2.set index false))
    then state.2 else state.2.set index false).length =
      state.2.length
  split_ifs <;> simp

/-- After any number of prune steps the matching request and the length of the mask are unchanged. -/
theorem matchingPruneStep_stateAfter_shape
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (initial : ValidEvenMatchingRequest P degrees × List Bool)
    (consumed : List ℕ) :
    (stateAfter
      (fun input :
        (ValidEvenMatchingRequest P degrees × List Bool) × ℕ =>
        matchingPruneStep P degrees input.1 input.2)
      initial consumed).1 = initial.1 ∧
    (stateAfter
      (fun input :
        (ValidEvenMatchingRequest P degrees × List Bool) × ℕ =>
        matchingPruneStep P degrees input.1 input.2)
      initial consumed).2.length = initial.2.length := by
  induction consumed using List.reverseRecOn with
  | nil => simp
  | append_singleton consumed index ih =>
      simp only [stateAfter_append_singleton]
      constructor
      · rw [matchingPruneStep_request]
        exact ih.1
      · rw [matchingPruneStep_length]
        exact ih.2

/-- The fold's physical state size is constant, independently of how
many masked Pfaffian queries have been performed. -/
theorem matchingPruneStep_prefixBound
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :
    IntermediateStateSizeBound
      (stateEncoding P degrees) natBitEncoding
      (fun input :
        (ValidEvenMatchingRequest P degrees × List Bool) × ℕ =>
        matchingPruneStep P degrees input.1 input.2)
      (monomialMajorant 1 1) := by
  intro initial entries consumed remaining hsplit
  have hshape := matchingPruneStep_stateAfter_shape
    P degrees initial consumed
  let result := stateAfter
    (fun input :
      (ValidEvenMatchingRequest P degrees × List Bool) × ℕ =>
      matchingPruneStep P degrees input.1 input.2)
    initial consumed
  have hsize : (stateEncoding P degrees).size result =
      (stateEncoding P degrees).size initial := by
    simp only [stateEncoding, prodBitEncoding_size]
    rw [hshape.1, boolListEncoding_size_eq,
      boolListEncoding_size_eq, hshape.2]
  rw [hsize]
  simp only [monomialMajorant_eval, pow_one,
    inputEncoding, prodBitEncoding_size]
  omega

/-- Standard TM2 fold over any physically supplied list of row indices. -/
noncomputable def matchingPruneFoldProgram
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ) :
    Program
      ((ValidEvenMatchingRequest P degrees × List Bool) × List ℕ)
      (ValidEvenMatchingRequest P degrees × List Bool)
      (inputEncoding (stateEncoding P degrees)
        natBitEncoding)
      (stateEncoding P degrees) :=
  threadedListFold
    (stateEncoding P degrees) natBitEncoding
    (matchingPruneStepProgram P degrees)
    1 1 (matchingPruneStep_prefixBound P degrees)

/-- The prune fold program computes the pruned mask. -/
@[simp] theorem matchingPruneFoldProgram_run
    {d : ℕ} (P : Presentation d)
    (degrees : List ℕ)
    (state : ValidEvenMatchingRequest P degrees × List Bool)
    (indices : List ℕ) :
    (matchingPruneFoldProgram P degrees).run
      (state, indices) =
    indices.foldl
      (fun current index =>
        matchingPruneStep P degrees current index)
      state := rfl

end SymPlGH.Bridge
