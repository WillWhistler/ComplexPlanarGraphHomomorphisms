module

public import SymPlGH.Bridge.Numeric.NumericDirectedReachRoundProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic.Linarith

/-!
# Source-paid directed closure iteration

Each marked round retains the complete ordered edge row. Deduplication
keeps every intermediate reached row inside the finite pool of the
initial values and edge targets. This supplies the polynomial state
bound required by the standard two-tape threaded fold.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericDirectedReachFoldProgram.N := natBitEncoding
open NumericDirectedReachFoldProgram
abbrev NumericDirectedReachFoldProgram.Row := listBitEncoding N
abbrev NumericDirectedReachFoldProgram.Edge := prodBitEncoding N N
abbrev NumericDirectedReachFoldProgram.Edges := listBitEncoding Edge
abbrev NumericDirectedReachFoldProgram.State := prodBitEncoding Edges Row

/-- One round of directed reachability, paid by a marker. -/
noncomputable def numericDirectedReachMarkerStep
    (input : ((List (ℕ × ℕ) × List ℕ) × Unit)) :
    List (ℕ × ℕ) × List ℕ :=
  (input.1.1, numericDirectedReachRoundProgram.run input.1)

/-- The polynomial-time program sending `(state, marker)` to `numericDirectedReachMarkerStep
    (state, marker)`. -/
noncomputable def numericDirectedReachMarkerStepProgram :
    Program ((List (ℕ × ℕ) × List ℕ) × Unit)
      (List (ℕ × ℕ) × List ℕ)
      (stepInputEncoding State unitBitEncoding) State := by
  let state := projectFirst State unitBitEncoding
  let edges := (projectFirst Edges Row).comp state
  let next := numericDirectedReachRoundProgram.comp state
  exact (edges.fanout next).transport
    numericDirectedReachMarkerStep (fun _ => rfl)

/-- `numericDirectedReachMarkerStepProgram` computes `numericDirectedReachMarkerStep`. -/
@[simp] theorem numericDirectedReachMarkerStepProgram_run
    (state : List (ℕ × ℕ) × List ℕ) (marker : Unit) :
    numericDirectedReachMarkerStepProgram.run (state, marker) =
      numericDirectedReachMarkerStep (state, marker) := rfl

/-- Every prefix preserves the input edge row and uses only initial
values or literal edge targets. -/
theorem numeric_directed_reach_prefix_invariant
    (edges : List (ℕ × ℕ)) (initial : List ℕ)
    (markers : List Unit) :
    let result := stateAfter numericDirectedReachMarkerStep
      (edges, initial) markers
    result.1 = edges ∧
      (∀ value ∈ result.2,
        value ∈ initial ∨
          ∃ edge ∈ edges, value = edge.2) ∧
      result.2.length ≤
        (initial ++ edges.map Prod.snd).length := by
  induction markers using List.reverseRecOn with
  | nil =>
      simp only [stateAfter_nil, true_and]
      constructor
      · intro value hvalue
        exact Or.inl hvalue
      · simp
  | append_singleton consumed marker ih =>
      rw [stateAfter_append_singleton]
      let previous := stateAfter numericDirectedReachMarkerStep
        (edges, initial) consumed
      rcases ih with ⟨hedges, hmembers, hlength⟩
      have hnextMembers :
          ∀ value ∈ numericDirectedReachRoundProgram.run
              (edges, previous.2),
            value ∈ initial ∨
              ∃ edge ∈ edges, value = edge.2 := by
        intro value hvalue
        rcases (mem_numericDirectedReachRoundProgram_run
          edges previous.2 value).mp hvalue with
          hprevious | ⟨edge, hedge, _, rfl⟩
        · exact hmembers value hprevious
        · exact Or.inr ⟨edge, hedge, rfl⟩
      have hnextLength :
          (numericDirectedReachRoundProgram.run
              (edges, previous.2)).length ≤
            (initial ++ edges.map Prod.snd).length := by
        apply List.Nodup.length_le_of_subset
          (numericDirectedReachRoundProgram_nodup
            edges previous.2)
        intro value hvalue
        rcases hnextMembers value hvalue with
          hinit | ⟨edge, hedge, htarget⟩
        · simp [hinit]
        · exact List.mem_append.mpr (Or.inr
            (List.mem_map.mpr ⟨edge, hedge, htarget.symm⟩))
      change previous.1 = edges ∧
        (∀ value ∈ numericDirectedReachRoundProgram.run previous,
          value ∈ initial ∨
            ∃ edge ∈ edges, value = edge.2) ∧
        (numericDirectedReachRoundProgram.run previous).length ≤
          (initial ++ edges.map Prod.snd).length
      have hp : previous = (edges, previous.2) :=
        Prod.ext hedges rfl
      rw [hp]
      exact ⟨rfl, hnextMembers, hnextLength⟩

private theorem numericDirectedPool_length_le_stateSize
    (edges : List (ℕ × ℕ)) (initial : List ℕ) :
    (initial ++ edges.map Prod.snd).length ≤
      State.size (edges, initial) := by
  have hi := length_le_listBitEncodingSize N initial
  have he := length_le_listBitEncodingSize Edge edges
  change initial.length ≤ Row.size initial at hi
  change edges.length ≤ Edges.size edges at he
  simp only [List.length_append, List.length_map,
    State, prodBitEncoding_size] at ⊢
  omega

private theorem numericDirectedPool_value_size_le_stateSize
    (edges : List (ℕ × ℕ)) (initial : List ℕ)
    (value : ℕ)
    (hvalue : value ∈ initial ∨
      ∃ edge ∈ edges, value = edge.2) :
    N.size value ≤ State.size (edges, initial) := by
  rcases hvalue with hinit | ⟨edge, hedge, htarget⟩
  · have hsize := elementSize_le_listBitEncodingSize N hinit
    change N.size value ≤ Row.size initial at hsize
    simp only [State, prodBitEncoding_size] at ⊢
    omega
  · have hsize := elementSize_le_listBitEncodingSize Edge hedge
    change Edge.size edge ≤ Edges.size edges at hsize
    rw [htarget]
    simp only [State, Edge, prodBitEncoding_size] at ⊢ hsize
    omega

/-- The intermediate states of the directed reachability fold satisfy a polynomial size bound. -/
theorem numericDirectedReachMarkerStep_prefixBound :
    IntermediateStateSizeBound State unitBitEncoding
      numericDirectedReachMarkerStep (monomialMajorant 8 2) := by
  intro initial entries consumed remaining hsplit
  rcases initial with ⟨edges, reached⟩
  let result := stateAfter numericDirectedReachMarkerStep
    (edges, reached) consumed
  have hinvariant :=
    numeric_directed_reach_prefix_invariant edges reached consumed
  change result.1 = edges ∧
    (∀ value ∈ result.2,
      value ∈ reached ∨ ∃ edge ∈ edges, value = edge.2) ∧
    result.2.length ≤
      (reached ++ edges.map Prod.snd).length at hinvariant
  rcases hinvariant with ⟨hedges, hmembers, hlength⟩
  let size := State.size (edges, reached)
  have hcount : result.2.length ≤ size :=
    hlength.trans
      (numericDirectedPool_length_le_stateSize edges reached)
  have hentries : ∀ value ∈ result.2,
      N.size value ≤ size := by
    intro value hvalue
    exact numericDirectedPool_value_size_le_stateSize
      edges reached value (hmembers value hvalue)
  have hrow := listBitEncoding_size_le N result.2 size hentries
  have hedgeSize :
      2 * Edges.size edges + 1 ≤ size := by
    dsimp only [size]
    simp only [State, prodBitEncoding_size]
    omega
  have hresult : State.size result ≤
      8 * (size + 1) ^ 2 := by
    have hmul := Nat.mul_le_mul_right (size + 1) hcount
    have hfirst : State.size result =
        2 * Edges.size edges + 1 + Row.size result.2 := by
      simp only [State, prodBitEncoding_size]
      rw [hedges]
    rw [hfirst]
    nlinarith
  have hinput : size ≤
      (inputEncoding State unitBitEncoding).size
        ((edges, reached), entries) := by
    change size ≤
      (prodBitEncoding State
        (listBitEncoding unitBitEncoding)).size
          ((edges, reached), entries)
    rw [prodBitEncoding_size]
    change State.size (edges, reached) ≤
      2 * State.size (edges, reached) + 1 +
        (listBitEncoding unitBitEncoding).size entries
    omega
  calc
    State.size result ≤ 8 * (size + 1) ^ 2 := hresult
    _ ≤ 8 *
        ((inputEncoding State unitBitEncoding).size
          ((edges, reached), entries) + 1) ^ 2 := by
          exact Nat.mul_le_mul_left 8
            (Nat.pow_le_pow_left (Nat.add_le_add_right hinput 1) 2)
    _ = (monomialMajorant 8 2).eval
        ((inputEncoding State unitBitEncoding).size
          ((edges, reached), entries)) := by
          simp only [monomialMajorant_eval]

/-- Standard polynomial-time two-tape fold over explicit source-paid
round markers. -/
noncomputable def numericDirectedReachFoldProgram :
    Program ((List (ℕ × ℕ) × List ℕ) × List Unit)
      (List (ℕ × ℕ) × List ℕ)
      (inputEncoding State unitBitEncoding) State :=
  threadedListFold State unitBitEncoding
    numericDirectedReachMarkerStepProgram 8 2
    numericDirectedReachMarkerStep_prefixBound

/-- `numericDirectedReachFoldProgram` iterates its step over the given list. -/
@[simp] theorem numericDirectedReachFoldProgram_run
    (state : List (ℕ × ℕ) × List ℕ)
    (markers : List Unit) :
    numericDirectedReachFoldProgram.run (state, markers) =
      stateAfter numericDirectedReachMarkerStep state markers := rfl

end SymPlGH.Bridge
