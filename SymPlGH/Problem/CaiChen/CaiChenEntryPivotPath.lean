module

public import SymPlGH.Problem.CaiChen.CaiChenEntryOracleRecurrence
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Encoding.FinListUniformSize

/-!
# The selected prefix sequence of a record

A fixed pivot selector advances the current prefix by one
coordinate. The state keeps the source once and records the
prefix presented to each selector. The round count is
provided by a list of physical markers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {Context : Type} {d : ℕ}

/-- A pivot path of a record: a context, a prefix and the selected rows. -/
abbrev RecordPivotPath (Context : Type) (d : ℕ) :=
  Context × (List (Fin d) × List (List (Fin d)))

/-- The bit encoding of `RecordPivotPath Context d`. -/
abbrev recordPivotPathBits (contextBits : BitEncoding Context) (d : ℕ) :
    BitEncoding (RecordPivotPath Context d) :=
  let prefixBits := listBitEncoding (finBitEncoding d)
  prodBitEncoding contextBits (prodBitEncoding prefixBits (listBitEncoding prefixBits))

/-- Append the selected pivot and keep the prefix at which
it was chosen. -/
def recordPivotPathStep (pivot : RecordEntryQuery Context d → Fin d)
    (input : RecordPivotPath Context d × Unit) : RecordPivotPath Context d :=
  let state := input.1
  (state.1, (state.2.1 ++ [pivot (state.1, state.2.1)], state.2.2 ++ [state.2.1]))

variable (contextBits : BitEncoding Context)
  (pivot : Program (RecordEntryQuery Context d) (Fin d)
    (recordEntryQueryBits contextBits) (finBitEncoding d))

local notation "S" => recordPivotPathBits contextBits d

def recordPivotPathStepProgram :
    Program (RecordPivotPath Context d × Unit) (RecordPivotPath Context d)
      (stepInputEncoding S unitBitEncoding) S := by
  let D := finBitEncoding d
  let A := listBitEncoding D
  let H := listBitEncoding A
  let state := projectFirst S unitBitEncoding
  let input := (projectFirst contextBits (prodBitEncoding A H)).comp state
  let paths := (projectSecond contextBits (prodBitEncoding A H)).comp state
  let pre := (projectFirst A H).comp paths
  let history := (projectSecond A H).comp paths
  let colour := (singletonFramedList D).comp (pivot.comp (input.fanout pre))
  let nextPrefix := (appendFramedList D).comp (pre.fanout colour)
  let nextHistory := (appendFramedList A).comp (history.fanout ((singletonFramedList A).comp pre))
  exact input.fanout (nextPrefix.fanout nextHistory)

private theorem recordPivotPathStepProgram_run
    (state : RecordPivotPath Context d) (token : Unit) :
    (recordPivotPathStepProgram contextBits pivot).run (state, token) =
      recordPivotPathStep pivot.run (state, token) := rfl

private theorem recordPivotPath_prefix_lengths
    (choose : RecordEntryQuery Context d → Fin d)
    (start : RecordPivotPath Context d) (steps : List Unit) (bound : ℕ)
    (initial : start.2.1.length ≤ bound)
    (previous : ∀ pre ∈ start.2.2, pre.length ≤ bound) :
    let result := stateAfter (recordPivotPathStep choose) start steps
    result.1 = start.1 ∧
      result.2.1.length = start.2.1.length + steps.length ∧
      result.2.2.length = start.2.2.length + steps.length ∧
      ∀ pre ∈ result.2.2, pre.length ≤ bound + steps.length := by
  induction steps using List.reverseRecOn with
  | nil =>
    simp only [stateAfter, List.foldl_nil, List.length_nil, Nat.add_zero, true_and]
    exact previous
  | append_singleton rest token ih =>
    obtain ⟨host, count, history, earlier⟩ := ih
    simp only [stateAfter_append_singleton, recordPivotPathStep, List.length_append,
      List.length_singleton, List.mem_append, List.mem_singleton]
    refine ⟨host, by omega, by omega, ?_⟩
    intro pre hit
    rcases hit with old | new
    · have length := earlier pre old
      omega
    · rw [new, count]
      omega

theorem recordPivotPath_prefixBound :
    IntermediateStateSizeBound S unitBitEncoding (recordPivotPathStepProgram contextBits pivot).run
      (monomialMajorant (40 * (finBitEncodingUniformBound d + 1)) 2) := by
  intro state entries consumed remaining split
  let A := listBitEncoding (finBitEncoding d)
  let H := listBitEncoding A
  let W := (inputEncoding S unitBitEncoding).size (state, entries)
  let b := finBitEncodingUniformBound d + 1
  let result := stateAfter (recordPivotPathStep pivot.run) state consumed
  have hW : W = 2 * (2 * contextBits.size state.1 + 1 +
      (2 * A.size state.2.1 + 1 + H.size state.2.2)) + 1 +
      (listBitEncoding unitBitEncoding).size entries := by
    simp [W, recordPivotPathBits, A, H, prodBitEncoding_size]
  have hostSize : contextBits.size state.1 ≤ W := by omega
  have prefixSize : A.size state.2.1 ≤ W := by omega
  have historySize : H.size state.2.2 ≤ W := by omega
  have entrySize : (listBitEncoding unitBitEncoding).size entries ≤ W := by omega
  have rounds : consumed.length ≤ W := by
    have all := (length_le_listBitEncodingSize unitBitEncoding entries).trans entrySize
    rw [split, List.length_append] at all
    omega
  have initial := (length_le_listBitEncodingSize (finBitEncoding d) state.2.1).trans prefixSize
  have initialHistory := (length_le_listBitEncodingSize A state.2.2).trans historySize
  have previous (pre : List (Fin d)) (mem : pre ∈ state.2.2) : pre.length ≤ W :=
    (length_le_listBitEncodingSize (finBitEncoding d) pre).trans
      ((elementSize_le_listBitEncodingSize A mem).trans historySize)
  obtain ⟨same, prefixLength, historyLength, prefixes⟩ :=
    recordPivotPath_prefix_lengths pivot.run state consumed W initial previous
  have hb : 1 ≤ b := by dsimp [b]; omega
  have tupleBound (pre : List (Fin d)) (size : pre.length ≤ 2 * W) :
      A.size pre ≤ 4 * b * (W + 1) := by
    have base := finListBitEncoding_size_le_uniformBound d pre
    have grow := Nat.mul_le_mul_right b size
    change A.size pre ≤ 2 * (pre.length * b + 1) at base
    nlinarith
  have lastLength : result.2.1.length ≤ 2 * W := by
    change result.2.1.length = state.2.1.length + consumed.length at prefixLength
    omega
  have lastSize := tupleBound result.2.1 lastLength
  have printBound (pre : List (Fin d)) (mem : pre ∈ result.2.2) :
      A.size pre ≤ 4 * b * (W + 1) :=
    tupleBound pre (by have len := prefixes pre mem; omega)
  have printed : H.size result.2.2 ≤ 2 * (2 * W * (4 * b * (W + 1) + 1) + 1) := by
    have hlen : result.2.2.length ≤ 2 * W := by
      change result.2.2.length = state.2.2.length + consumed.length at historyLength
      omega
    have hcount := Nat.mul_le_mul_right (4 * b * (W + 1) + 1) hlen
    have size : H.size result.2.2 ≤
        2 * (result.2.2.length * (4 * b * (W + 1) + 1) + 1) :=
      listBitEncoding_size_le A result.2.2 (4 * b * (W + 1)) printBound
    exact size.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hcount 1))
  have sameStep : (recordPivotPathStepProgram contextBits pivot).run = recordPivotPathStep pivot.run := by
    funext input
    exact recordPivotPathStepProgram_run contextBits pivot input.1 input.2
  rw [sameStep]
  change (S).size result ≤ (monomialMajorant (40 * b) 2).eval W
  have reads : (S).size result = 2 * contextBits.size result.1 + 1 +
      (2 * A.size result.2.1 + 1 + H.size result.2.2) := by
    simp [recordPivotPathBits, prodBitEncoding_size, A, H]
  change result.1 = state.1 at same
  rw [reads, same, monomialMajorant_eval]
  have hbW : W ≤ b * W := by
    simpa only [one_mul] using Nat.mul_le_mul_right W hb
  have squareControl : b * W ≤ b * W ^ 2 + b := by
    cases W with
    | zero => simp
    | succ n =>
      have grow := Nat.mul_le_mul_left b (show n + 1 ≤ (n + 1) ^ 2 by nlinarith)
      nlinarith
  nlinarith [Nat.zero_le (b * W ^ 2)]

/-- Print the full sequence of selected prefixes in
polynomial time in the original source and round markers. -/
def recordPivotPathProgram :
    Program (RecordPivotPath Context d × List Unit) (RecordPivotPath Context d)
      (inputEncoding S unitBitEncoding) S :=
  threadedListFold S unitBitEncoding (recordPivotPathStepProgram contextBits pivot)
    (40 * (finBitEncodingUniformBound d + 1)) 2 (recordPivotPath_prefixBound contextBits pivot)

end SymPlGH.Problem.CaiChen
