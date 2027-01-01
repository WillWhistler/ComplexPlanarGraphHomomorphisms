module

public import SymPlGH.Bridge.Numeric.NumericPrimalTreePrefix
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Source-paid bounded primal-tree scan

One marker requests one deterministic first-crossing scan. The endpoint
row remains fixed; a successful scan adds one encoded vertex ID and one
encoded selected-dart record. Both values have bit length bounded by the
initial endpoint row, so every prefix state has quadratic encoded size.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_numericPrimalTreeFoldProgram := natBitEncoding
abbrev LN_numericPrimalTreeFoldProgram := listBitEncoding N_numericPrimalTreeFoldProgram
abbrev NumericPrimalTreeFoldProgram.Edge := prodBitEncoding N_numericPrimalTreeFoldProgram N_numericPrimalTreeFoldProgram
open NumericPrimalTreeFoldProgram
abbrev NumericPrimalTreeFoldProgram.Edges := listBitEncoding Edge
abbrev NumericPrimalTreeFoldProgram.Tail := prodBitEncoding LN_numericPrimalTreeFoldProgram Edges
abbrev NumericPrimalTreeFoldProgram.State := prodBitEncoding Edges Tail

/-- A successful first-crossing scan returns two integers whose binary
lengths are bounded by the encoded physical endpoint row. -/
private theorem numericPrimalCrossing_value_size
    (endpoints : List (ℕ × ℕ)) (reached : List ℕ)
    (dart parent child : ℕ)
    (h : numericPrimalFirstCrossingProgram.run
      (endpoints, reached) = some (dart, parent, child)) :
    N_numericPrimalTreeFoldProgram.size child ≤ Edges.size endpoints ∧
      N_numericPrimalTreeFoldProgram.size dart ≤ Edges.size endpoints := by
  obtain ⟨hdart, hedge, _, _⟩ :=
    numericPrimalFirstCrossingProgram_some
      endpoints reached dart (parent, child) h
  have hentry : (parent, child) ∈ endpoints := by
    have hget : endpoints[dart]? = some (parent, child) := by
      simpa [List.getElem?_eq_getElem hdart] using hedge
    exact List.mem_of_getElem? hget
  have hedgeSize := elementSize_le_listBitEncodingSize Edge hentry
  have hlength := length_le_listBitEncodingSize Edge endpoints
  have hdartSize : N_numericPrimalTreeFoldProgram.size dart ≤ dart := by
    simpa only [natBitEncoding_size_eq_natSize] using
      natSize_le_self dart
  dsimp only [Edges, Edge, N_numericPrimalTreeFoldProgram] at *
  simp only [prodBitEncoding_size] at hedgeSize
  exact ⟨by omega, by omega⟩

/-- One scan step increases the complete encoded state by at most a
linear function of the fixed endpoint-row size. -/
private theorem numericPrimalTreeStep_size_le
    (state : NumericPrimalTreeState) (marker : Unit) :
    State.size (numericPrimalTreeStep (state, marker)) ≤
      State.size state + 16 * (Edges.size state.1 + 1) := by
  rcases state with ⟨endpoints, reached, selected⟩
  cases h : numericPrimalFirstCrossingProgram.run
      (endpoints, reached) with
  | none =>
      simp only [numericPrimalTreeStep, h]
      omega
  | some item =>
      rcases item with ⟨dart, parent, child⟩
      obtain ⟨hchild, hdart⟩ :=
        numericPrimalCrossing_value_size
          endpoints reached dart parent child h
      have hr := listBitEncoding_size_append N_numericPrimalTreeFoldProgram reached [child]
      have hs := listBitEncoding_size_append Edge
        selected [(child, dart)]
      have hr1 : LN_numericPrimalTreeFoldProgram.size [child] =
          2 * (N_numericPrimalTreeFoldProgram.size child + 2) := by
        simp [LN_numericPrimalTreeFoldProgram, listEncodingTokenCount]
      have hs1 : Edges.size [(child, dart)] =
          2 * (Edge.size (child, dart) + 2) := by
        simp [Edges, listEncodingTokenCount]
      rw [hr1] at hr
      rw [hs1] at hs
      simp only [numericPrimalTreeStep, h]
      dsimp only [State, Tail, Edges, Edge, LN_numericPrimalTreeFoldProgram, N_numericPrimalTreeFoldProgram] at *
      simp only [prodBitEncoding_size] at ⊢ hs
      omega

/-- Every prefix state keeps the same physical endpoint row. -/
theorem numericPrimalTreeFold_endpoints
    (initial : NumericPrimalTreeState)
    (markers : List Unit) :
    (stateAfter numericPrimalTreeStep initial markers).1 =
      initial.1 := by
  induction markers using List.reverseRecOn with
  | nil => rfl
  | append_singleton consumed marker ih =>
      rw [stateAfter_append_singleton,
        numericPrimalTreeStep_endpoints, ih]

/-- Each marker can add at most one fixed-row-sized record. -/
theorem numericPrimalTreeFold_size_le
    (initial : NumericPrimalTreeState)
    (markers : List Unit) :
    State.size
      (stateAfter numericPrimalTreeStep initial markers) ≤
      State.size initial +
        16 * markers.length * (Edges.size initial.1 + 1) := by
  induction markers using List.reverseRecOn with
  | nil => simp
  | append_singleton consumed marker ih =>
      rw [stateAfter_append_singleton]
      have hstep := numericPrimalTreeStep_size_le
        (stateAfter numericPrimalTreeStep initial consumed)
        marker
      rw [numericPrimalTreeFold_endpoints] at hstep
      simp only [List.length_append, List.length_singleton]
      nlinarith

/-- Quadratic intermediate-state envelope for any physically present
prefix of the marker row. -/
theorem numericPrimalTreeStep_prefixBound :
    IntermediateStateSizeBound State unitBitEncoding
      numericPrimalTreeStep (monomialMajorant 32 2) := by
  intro initial entries consumed remaining hsplit
  let inputSize :=
    (inputEncoding State unitBitEncoding).size
      (initial, entries)
  have hsize := numericPrimalTreeFold_size_le
    initial consumed
  have hconsumed : consumed.length ≤ entries.length := by
    rw [hsplit]
    simp
  have hentries : entries.length ≤ inputSize := by
    have hrow := length_le_listBitEncodingSize
      unitBitEncoding entries
    dsimp only [inputSize, inputEncoding]
    simp only [prodBitEncoding_size]
    omega
  have hinitial : State.size initial ≤ inputSize := by
    dsimp only [inputSize, inputEncoding]
    simp only [prodBitEncoding_size]
    omega
  have hendpoints : Edges.size initial.1 ≤
      State.size initial := by
    rcases initial with ⟨endpoints, reached, selected⟩
    simp only [State, Tail, prodBitEncoding_size]
    omega
  have hproduct :
      consumed.length * (Edges.size initial.1 + 1) ≤
        inputSize * (inputSize + 1) :=
    Nat.mul_le_mul (hconsumed.trans hentries)
      (Nat.add_le_add_right (hendpoints.trans hinitial) 1)
  calc
    State.size
        (stateAfter numericPrimalTreeStep initial consumed) ≤
        State.size initial +
          16 * consumed.length *
            (Edges.size initial.1 + 1) := hsize
    _ ≤ 32 * (inputSize + 1) ^ 2 := by
      nlinarith
    _ = (monomialMajorant 32 2).eval inputSize := by
      simp only [monomialMajorant_eval]

/-- A source-paid standard two-tape machine for a supplied row of
bounded deterministic primal-tree growth requests. -/
noncomputable def numericPrimalTreeFoldProgram :
    Program
      (NumericPrimalTreeState × List Unit)
      NumericPrimalTreeState
      (inputEncoding State unitBitEncoding) State :=
  threadedListFold State unitBitEncoding
    numericPrimalTreeStepProgram 32 2
    numericPrimalTreeStep_prefixBound

/-- `numericPrimalTreeFoldProgram` iterates its step over the given list. -/
@[simp] theorem numericPrimalTreeFoldProgram_run
    (initial : NumericPrimalTreeState)
    (markers : List Unit) :
    numericPrimalTreeFoldProgram.run (initial, markers) =
      stateAfter numericPrimalTreeStep initial markers := rfl

end SymPlGH.Bridge
