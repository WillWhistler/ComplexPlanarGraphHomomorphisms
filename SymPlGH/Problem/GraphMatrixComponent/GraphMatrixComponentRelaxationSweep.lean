module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentRelaxationStep
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic.NormNum

/-!
# Costed sweep of all graph-edge occurrences

One standard-TM2 threaded fold relaxes a framed label row once for
each physically stored edge occurrence. Its state has unchanged row
length and every numeric cell is one of the original labels (or zero),
so all prefix states have a quadratic bit envelope in the complete
input word. Repeated sweeps and graph-theoretic convergence are
separate.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Problem.CSP

abbrev GraphMatrixComponentRelaxationSweep.labelRowEncoding := listBitEncoding natBitEncoding
open GraphMatrixComponentRelaxationSweep

private theorem lookup_label_size_le
    (labels : List ℕ) (index bound : ℕ)
    (hlabels : ∀ value ∈ labels,
      natBitEncoding.size value ≤ bound) :
    natBitEncoding.size (labels[index]?.getD 0) ≤ bound := by
  cases hlookup : labels[index]? with
  | none =>
      simp only [hlookup, Option.getD_none]
      change (Computability.encodeNat 0).length ≤ bound
      have hzero : (Computability.encodeNat 0).length = 0 := rfl
      omega
  | some value =>
      have hmem : value ∈ labels := by
        obtain ⟨hindex, hvalue⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        simpa [hvalue] using List.getElem_mem hindex
      simpa [hlookup] using hlabels value hmem

private theorem relaxComponentLabels_value_size_le
    (labels : List ℕ) (edge : RawConstraint) (bound : ℕ)
    (hlabels : ∀ value ∈ labels,
      natBitEncoding.size value ≤ bound) :
    ∀ value ∈ relaxComponentLabels labels edge,
      natBitEncoding.size value ≤ bound := by
  let first := edge.scope[0]?.getD 0
  let second := edge.scope[1]?.getD 0
  let minimum := min (labels[first]?.getD 0)
    (labels[second]?.getD 0)
  have hminimum : natBitEncoding.size minimum ≤ bound := by
    rcases le_total (labels[first]?.getD 0)
        (labels[second]?.getD 0) with h | h
    · simpa [minimum, min_eq_left h] using
        lookup_label_size_le labels first bound hlabels
    · simpa [minimum, min_eq_right h] using
        lookup_label_size_le labels second bound hlabels
  intro value hvalue
  change value ∈ (labels.set first minimum).set second minimum at hvalue
  rcases List.mem_or_eq_of_mem_set hvalue with hfirst | rfl
  · rcases List.mem_or_eq_of_mem_set hfirst with hold | rfl
    · exact hlabels value hold
    · exact hminimum
  · exact hminimum

private theorem relax_prefix_invariant
    (initial : List ℕ) (consumed : List RawConstraint) :
    let state := stateAfter
      (fun input : List ℕ × RawConstraint =>
        relaxComponentLabels input.1 input.2)
      initial consumed
    state.length = initial.length ∧
      ∀ value ∈ state,
        natBitEncoding.size value ≤ labelRowEncoding.size initial := by
  induction consumed using List.reverseRecOn with
  | nil =>
      simp only [stateAfter_nil, eq_self_iff_true, true_and]
      intro value hvalue
      exact elementSize_le_listBitEncodingSize natBitEncoding hvalue
  | append_singleton used edge ih =>
      let state := stateAfter
        (fun input : List ℕ × RawConstraint =>
          relaxComponentLabels input.1 input.2) initial used
      obtain ⟨hlen, hsize⟩ := ih
      simp only [stateAfter_append_singleton]
      change (relaxComponentLabels state edge).length =
          initial.length ∧
        ∀ value ∈ relaxComponentLabels state edge,
          natBitEncoding.size value ≤ labelRowEncoding.size initial
      exact ⟨(relaxComponentLabels_length state edge).trans hlen,
        relaxComponentLabels_value_size_le state edge _ hsize⟩

/-- A quadratic envelope for every prefix state of one edge sweep. -/
theorem relaxComponentLabels_intermediateSize :
    IntermediateStateSizeBound labelRowEncoding
      RawConstraint.bitEncoding
      (fun input : List ℕ × RawConstraint =>
        relaxComponentLabels input.1 input.2)
      (monomialMajorant 8 2) := by
  intro initial entries consumed remaining _
  let N := (inputEncoding labelRowEncoding
    RawConstraint.bitEncoding).size (initial, entries)
  let state := stateAfter
    (fun input : List ℕ × RawConstraint =>
      relaxComponentLabels input.1 input.2) initial consumed
  obtain ⟨hlen, hvalues⟩ := relax_prefix_invariant initial consumed
  have hN : N = 2 * labelRowEncoding.size initial + 1 +
      (listBitEncoding RawConstraint.bitEncoding).size entries := by
    dsimp [N, inputEncoding]
    rw [prodBitEncoding_size]
  have hinitialLength : initial.length ≤ N := by
    have h := length_le_listBitEncodingSize natBitEncoding initial
    change initial.length ≤ labelRowEncoding.size initial at h
    rw [hN]
    omega
  have hstateLength : state.length ≤ N := by
    change state.length = initial.length at hlen
    omega
  have hstateSize := listBitEncoding_size_le
    natBitEncoding state (labelRowEncoding.size initial) hvalues
  have hbase : labelRowEncoding.size initial ≤ N := by
    rw [hN]
    omega
  have hmul : state.length *
      (labelRowEncoding.size initial + 1) ≤ N * (N + 1) :=
    Nat.mul_le_mul hstateLength (Nat.add_le_add_right hbase 1)
  change labelRowEncoding.size state ≤
    (monomialMajorant 8 2).eval N
  rw [monomialMajorant_eval]
  change labelRowEncoding.size state ≤ 8 * (N + 1) ^ 2
  nlinarith [hstateSize, hmul]

/-- The exact framed edge-list sweep, implemented by the standard
threaded-list TM2 host. -/
noncomputable def componentLabelSweepProgram :
    Program (List ℕ × List RawConstraint) (List ℕ)
      (inputEncoding labelRowEncoding RawConstraint.bitEncoding)
      labelRowEncoding :=
  threadedListFold labelRowEncoding RawConstraint.bitEncoding
    relaxComponentLabelsProgram 8 2
    relaxComponentLabels_intermediateSize

/-- The sweep program relaxes the labels along each edge in turn. -/
@[simp] theorem componentLabelSweepProgram_run
    (initial : List ℕ) (edges : List RawConstraint) :
    componentLabelSweepProgram.run (initial, edges) =
      edges.foldl (fun labels edge =>
        relaxComponentLabels labels edge) initial := rfl

end SymPlGH.Problem.GraphMatrix
