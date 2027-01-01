module

public import SymPlGH.Bridge.Numeric.NumericUndirectedReachRoundProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic.Linarith

/-!
# Source-paid iteration of undirected incidence closure

The edge list is retained through each reachability round. Every reached
number is either in the initial row or occurs as an endpoint of an
encoded edge. This finite source pool bounds all intermediate rows and
allows a standard-TM2 threaded fold over an explicit list of round
markers. Constructing those markers from a source vertex row is separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericUndirectedReachFoldProgram.N := natBitEncoding
open NumericUndirectedReachFoldProgram
abbrev NumericUndirectedReachFoldProgram.Row := listBitEncoding N
abbrev NumericUndirectedReachFoldProgram.Edge := prodBitEncoding N N
abbrev NumericUndirectedReachFoldProgram.Edges := listBitEncoding Edge
abbrev NumericUndirectedReachFoldProgram.State := prodBitEncoding Edges Row

/-- One marked closure round, retaining the complete source edge row. -/
noncomputable def numericUndirectedReachMarkerStep
    (input : ((List (ℕ × ℕ) × List ℕ) × Unit)) :
    List (ℕ × ℕ) × List ℕ :=
  (input.1.1, numericUndirectedReachRoundProgram.run input.1)

/-- The polynomial-time program sending `(state, marker)` to `numericUndirectedReachMarkerStep
    (state, marker)`. -/
noncomputable def numericUndirectedReachMarkerStepProgram :
    Program ((List (ℕ × ℕ) × List ℕ) × Unit)
      (List (ℕ × ℕ) × List ℕ)
      (stepInputEncoding State unitBitEncoding) State := by
  let state := projectFirst State unitBitEncoding
  let edges := (projectFirst Edges Row).comp state
  let next := numericUndirectedReachRoundProgram.comp state
  exact (edges.fanout next).transport
    numericUndirectedReachMarkerStep (fun _ => rfl)

/-- `numericUndirectedReachMarkerStepProgram` computes `numericUndirectedReachMarkerStep`. -/
@[simp] theorem numericUndirectedReachMarkerStepProgram_run
    (state : List (ℕ × ℕ) × List ℕ) (marker : Unit) :
    numericUndirectedReachMarkerStepProgram.run (state, marker) =
      numericUndirectedReachMarkerStep (state, marker) := rfl

/-- Each prefix stays within the finite pool of original reached
numbers and edge endpoints. The row is duplicate-free after a
nonempty prefix; the initial row need not be. -/
theorem numeric_undirected_reach_prefix_invariant
    (edges : List (ℕ × ℕ)) (initial : List ℕ)
    (markers : List Unit) :
    let result := stateAfter numericUndirectedReachMarkerStep
      (edges, initial) markers
    result.1 = edges ∧
      (∀ value ∈ result.2,
        value ∈ initial ∨
          (∃ edge ∈ edges, value = edge.1 ∨ value = edge.2)) ∧
      result.2.length ≤
        (initial ++ edges.map Prod.fst ++ edges.map Prod.snd).length := by
  induction markers using List.reverseRecOn with
  | nil =>
      simp only [stateAfter_nil, true_and]
      constructor
      · intro value hvalue
        exact Or.inl hvalue
      · simp
  | append_singleton consumed marker ih =>
      rw [stateAfter_append_singleton]
      let previous := stateAfter numericUndirectedReachMarkerStep
        (edges, initial) consumed
      rcases ih with ⟨hedges, hmembers, hlength⟩
      have hnextMembers :
          ∀ value ∈ numericUndirectedReachRoundProgram.run
              (edges, previous.2),
            value ∈ initial ∨
              (∃ edge ∈ edges,
                value = edge.1 ∨ value = edge.2) := by
        intro value hvalue
        rcases (mem_numericUndirectedReachRoundProgram_run
          edges previous.2 value).mp hvalue with
          hprevious | ⟨edge, hedge, hcase⟩
        · exact hmembers value hprevious
        · rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr ⟨edge, hedge, Or.inr rfl⟩
          · exact Or.inr ⟨edge, hedge, Or.inl rfl⟩
      have hnextLength :
          (numericUndirectedReachRoundProgram.run
              (edges, previous.2)).length ≤
            (initial ++ edges.map Prod.fst ++
              edges.map Prod.snd).length := by
        apply List.Nodup.length_le_of_subset
          (numericUndirectedReachRoundProgram_nodup
            edges previous.2)
        intro value hvalue
        rcases hnextMembers value hvalue with
          hinit | ⟨edge, hedge, hfirst | hsecond⟩
        · simp [hinit]
        · exact List.mem_append.mpr (Or.inl
            (List.mem_append.mpr (Or.inr
              (List.mem_map.mpr ⟨edge, hedge, hfirst.symm⟩))))
        · exact List.mem_append.mpr (Or.inr
            (List.mem_map.mpr ⟨edge, hedge, hsecond.symm⟩))
      change previous.1 = edges ∧
        (∀ value ∈ numericUndirectedReachRoundProgram.run previous,
          value ∈ initial ∨
            (∃ edge ∈ edges,
              value = edge.1 ∨ value = edge.2)) ∧
        (numericUndirectedReachRoundProgram.run previous).length ≤
          (initial ++ edges.map Prod.fst ++
            edges.map Prod.snd).length
      have hp : previous = (edges, previous.2) :=
        Prod.ext hedges rfl
      rw [hp]
      exact ⟨rfl, hnextMembers, hnextLength⟩

private theorem numericUndirectedPool_length_le_stateSize
    (edges : List (ℕ × ℕ)) (initial : List ℕ) :
    (initial ++ edges.map Prod.fst ++
      edges.map Prod.snd).length ≤
        State.size (edges, initial) := by
  have hi := length_le_listBitEncodingSize N initial
  have he := length_le_listBitEncodingSize Edge edges
  change initial.length ≤ Row.size initial at hi
  change edges.length ≤ Edges.size edges at he
  simp only [List.length_append, List.length_map,
    State, prodBitEncoding_size] at ⊢
  omega

private theorem numericUndirectedPool_value_size_le_stateSize
    (edges : List (ℕ × ℕ)) (initial : List ℕ)
    (value : ℕ)
    (hvalue : value ∈ initial ∨
      (∃ edge ∈ edges,
        value = edge.1 ∨ value = edge.2)) :
    N.size value ≤ State.size (edges, initial) := by
  rcases hvalue with hinit | ⟨edge, hedge, hfirst | hsecond⟩
  · have hsize := elementSize_le_listBitEncodingSize N hinit
    change N.size value ≤ Row.size initial at hsize
    simp only [State, prodBitEncoding_size] at ⊢
    omega
  · have hsize := elementSize_le_listBitEncodingSize Edge hedge
    change Edge.size edge ≤ Edges.size edges at hsize
    rw [hfirst]
    simp only [State, Edge, prodBitEncoding_size] at ⊢ hsize
    omega
  · have hsize := elementSize_le_listBitEncodingSize Edge hedge
    change Edge.size edge ≤ Edges.size edges at hsize
    rw [hsecond]
    simp only [State, Edge, prodBitEncoding_size] at ⊢ hsize
    omega

/-- One quadratic polynomial in the complete original state size
bounds every prefix of any physically framed round-marker row. -/
theorem numericUndirectedReachMarkerStep_prefixBound :
    IntermediateStateSizeBound State unitBitEncoding
      numericUndirectedReachMarkerStep (monomialMajorant 8 2) := by
  intro initial entries consumed remaining hsplit
  rcases initial with ⟨edges, reached⟩
  let result := stateAfter numericUndirectedReachMarkerStep
    (edges, reached) consumed
  have hinvariant :=
    numeric_undirected_reach_prefix_invariant edges reached consumed
  change result.1 = edges ∧
    (∀ value ∈ result.2,
      value ∈ reached ∨
        (∃ edge ∈ edges,
          value = edge.1 ∨ value = edge.2)) ∧
    result.2.length ≤
      (reached ++ edges.map Prod.fst ++
        edges.map Prod.snd).length at hinvariant
  rcases hinvariant with ⟨hedges, hmembers, hlength⟩
  let size := State.size (edges, reached)
  have hcount : result.2.length ≤ size :=
    hlength.trans
      (numericUndirectedPool_length_le_stateSize edges reached)
  have hentries : ∀ value ∈ result.2,
      N.size value ≤ size := by
    intro value hvalue
    exact numericUndirectedPool_value_size_le_stateSize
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

/-- Standard polynomial-time TM2 iteration over an explicit framed
round-marker row. -/
noncomputable def numericUndirectedReachFoldProgram :
    Program ((List (ℕ × ℕ) × List ℕ) × List Unit)
      (List (ℕ × ℕ) × List ℕ)
      (inputEncoding State unitBitEncoding) State :=
  threadedListFold State unitBitEncoding
    numericUndirectedReachMarkerStepProgram 8 2
    numericUndirectedReachMarkerStep_prefixBound

/-- `numericUndirectedReachFoldProgram` iterates its step over the given list. -/
@[simp] theorem numericUndirectedReachFoldProgram_run
    (state : List (ℕ × ℕ) × List ℕ)
    (markers : List Unit) :
    numericUndirectedReachFoldProgram.run (state, markers) =
      stateAfter numericUndirectedReachMarkerStep state markers := rfl

end SymPlGH.Bridge
