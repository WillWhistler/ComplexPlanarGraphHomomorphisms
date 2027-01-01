module

public import SymPlGH.Core.Native.NativeWordCursorStepProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Encoding.ListSizeMonotone
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith

/-!
# Polynomial-time writing of a word-cursor split

A cursor step keeps binary addresses and appends at most two
instructions. The whole prefix state has a quadratic bit bound in
the supplied framed replay tape and initial state.
-/

@[expose] public section

namespace SymPlGH.NativeOwner.WordCursor

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

private def addressBound (q : ℕ) (s : Replay) : Prop :=
  natBitEncoding.size s.1 ≤ q ∧ natBitEncoding.size s.2.1.1 ≤ q ∧ natBitEncoding.size s.2.1.2 ≤ q ∧
    ∀ node ∈ s.2.2, newNodeBits.size node ≤ 3*q+2

private theorem addressBound_start (state : Replay) (q : ℕ) (fits : replayBits.size state ≤ q) :
    addressBound q state := by
  rcases state with ⟨n, ⟨l, r⟩, code⟩
  simp only [replayBits, prodBitEncoding_size] at fits
  unfold addressBound
  change natBitEncoding.size n ≤ q ∧ natBitEncoding.size l ≤ q ∧ natBitEncoding.size r ≤ q ∧ _
  refine ⟨by omega, by omega, by omega, fun node mem => ?_⟩
  have belongs := bitEncoding_size_le_listBitEncoding_size_of_mem newNodeBits code node mem
  omega

private theorem addressBound_step (state : Replay) (frame : Frame) (q : ℕ)
    (fits : addressBound q state) (sibling : natBitEncoding.size frame.2.2 ≤ q) :
    addressBound (q+3) (replayStep state frame) := by
  rcases state with ⟨n, ⟨l, r⟩, code⟩
  rcases frame with ⟨dual, ⟨side, k⟩⟩
  rcases fits with ⟨hn, hl, hr, hc⟩
  change natBitEncoding.size n ≤ q at hn
  change natBitEncoding.size l ≤ q at hl
  change natBitEncoding.size r ≤ q at hr
  change ∀ node ∈ code, newNodeBits.size node ≤ 3*q+2 at hc
  have one : natBitEncoding.size (n+1) ≤ q+3 :=
    (natBitEncoding_size_add_le n 1).trans (by have h : natBitEncoding.size 1 = 1 := rfl; rw [h]; omega)
  have two : natBitEncoding.size (n+2) ≤ q+3 :=
    (natBitEncoding_size_add_le n 2).trans (by have h : natBitEncoding.size 2 = 2 := rfl; rw [h]; omega)
  change natBitEncoding.size k ≤ q at sibling
  cases dual <;> cases side <;>
    simp only [replayStep, addressBound] <;>
    refine ⟨by assumption, by omega, by omega, ?_⟩ <;>
    intro node mem <;> rcases List.mem_append.mp mem with old|added
  all_goals try exact (hc node old).trans (by omega)
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at added
    rcases added with rfl|rfl
    all_goals
      simp only [newNodeBits, sumBitEncoding_size_inl, sumBitEncoding_size_inr,
        prodBitEncoding_size]
      omega

private theorem replayStep_length (state : Replay) (frame : Frame) :
    (replayStep state frame).2.2.length ≤ state.2.2.length + 2 := by
  rcases state with ⟨n, ⟨l, r⟩, code⟩
  rcases frame with ⟨dual, ⟨side, k⟩⟩
  cases dual <;> cases side <;> simp [replayStep]

private theorem replayFold_bounds
    (state : Replay) (frames : List Frame) (q : ℕ) (fits : addressBound q state)
    (allFit : ∀ f ∈ frames, natBitEncoding.size f.2.2 ≤ q) :
    let final := frames.foldl replayStep state
    addressBound (q+3*frames.length) final ∧
      final.2.2.length ≤ state.2.2.length + 2*frames.length := by
  induction frames generalizing state q with
  | nil => simpa using fits
  | cons head tail ih =>
      have read := ih (replayStep state head) (q+3) (addressBound_step state head q fits
        (allFit head List.mem_cons_self))
        (fun f member => (allFit f (List.mem_cons_of_mem head member)).trans (by omega))
      simp only [List.length_cons, List.foldl_cons]
      have same : q + 3 * (tail.length + 1) = q + 3 + 3 * tail.length := by omega
      rw [same]
      refine ⟨read.1, ?_⟩
      have hstep := replayStep_length state head
      have hend := read.2
      omega

theorem replay_prefix_bound :
    IntermediateStateSizeBound replayBits frameBits replayStepProgram.run (monomialMajorant 96 2) := by
  intro initial entries consumed remaining split
  let B := (inputEncoding replayBits frameBits).size (initial, entries)
  have parts : B = 2*replayBits.size initial + 1 + (listBitEncoding frameBits).size entries :=
    prodBitEncoding_size _ _ _
  have initialFits : replayBits.size initial ≤ B := by omega
  have entryFits (frame : Frame) (inPrefix : frame ∈ consumed) : natBitEncoding.size frame.2.2 ≤ B := by
    have contained : frame ∈ entries := by
      rw [split]
      exact List.mem_append_left remaining inPrefix
    have fits := bitEncoding_size_le_listBitEncoding_size_of_mem frameBits entries frame contained
    have addressFits : natBitEncoding.size frame.2.2 ≤ frameBits.size frame := by
      simp only [frameBits, prodBitEncoding_size]
      omega
    exact addressFits.trans (fits.trans (by omega))
  have steps : consumed.length ≤ B := by
    have h := length_le_listBitEncodingSize frameBits entries
    rw [split, List.length_append] at h
    have bits : (listBitEncoding frameBits).size entries ≤ B := by omega
    rw [split] at bits
    omega
  have codeLength : initial.2.2.length ≤ B := by
    have h := length_le_listBitEncodingSize newNodeBits initial.2.2
    rw [replayBits, prodBitEncoding_size, prodBitEncoding_size] at initialFits
    omega
  let T := consumed.foldl replayStep initial
  have final := replayFold_bounds initial consumed B (addressBound_start initial B initialFits) entryFits
  change addressBound (B + 3*consumed.length) T ∧ T.2.2.length ≤ _ at final
  obtain ⟨⟨nextFit, leftFit, rightFit, codeFit⟩, count⟩ := final
  have elemFit (node : NewNode) (mem : node ∈ T.2.2) : newNodeBits.size node ≤ 12*B+2 :=
    (codeFit node mem).trans (by omega)
  have encoded := listBitEncoding_size_le newNodeBits T.2.2 (12*B+2) elemFit
  have rowLength : T.2.2.length ≤ 3*B := by omega
  have codeFits : (listBitEncoding newNodeBits).size T.2.2 ≤ 2*((3*B)*(12*B+3)+1) := by
    exact encoded.trans (by gcongr)
  simp only [stateAfter, replayStepProgram_run, monomialMajorant_eval]
  change replayBits.size T ≤ 96*(B+1)^2
  rw [replayBits, prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size]
  nlinarith

/-- The replay is a standard TM2 program with its bit-size bound
derived from the supplied initial state and cursor instructions. -/
noncomputable def replayProgram :
    Program (Replay × List Frame) Replay (inputEncoding replayBits frameBits) replayBits :=
  threadedListFold replayBits frameBits replayStepProgram 96 2 replay_prefix_bound

end SymPlGH.NativeOwner.WordCursor
