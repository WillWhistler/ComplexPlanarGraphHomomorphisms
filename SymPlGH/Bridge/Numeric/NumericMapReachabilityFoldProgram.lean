module

public import SymPlGH.Bridge.Numeric.NumericMapReachabilityRoundProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Costed bounded closure over two numeric successor tables

One unit marker causes one complete closure round. The state retains both
source tables and a duplicate-free reached row. All values in every
intermediate row come from the initial row, one source table, or the
out-of-range default zero. This gives a quadratic bit-size envelope and
makes the threaded standard two-tape fold available for an arbitrary
physically framed marker list.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericMapReachabilityFoldProgram.N := natBitEncoding
open NumericMapReachabilityFoldProgram
abbrev NumericMapReachabilityFoldProgram.Row := listBitEncoding N
abbrev NumericMapReachabilityFoldProgram.Tables := prodBitEncoding Row Row
abbrev NumericMapReachabilityFoldProgram.State := prodBitEncoding Tables Row

/-- One marker advances the reached row by one certified closure round. -/
noncomputable def numericMapReachMarkerStep
    (input : ((List ℕ × List ℕ) × List ℕ) × Unit) :
    (List ℕ × List ℕ) × List ℕ :=
  (input.1.1, numericMapReachRoundProgram.run input.1)

/-- A standard TM2 client for one marked closure step. -/
noncomputable def numericMapReachMarkerStepProgram :
    Program (((List ℕ × List ℕ) × List ℕ) × Unit)
      ((List ℕ × List ℕ) × List ℕ)
      (stepInputEncoding State unitBitEncoding) State := by
  let state : Program _ _ (stepInputEncoding State unitBitEncoding)
      State := projectFirst State unitBitEncoding
  let tables : Program _ _ (stepInputEncoding State unitBitEncoding)
      Tables := (projectFirst Tables Row).comp state
  let next : Program _ _ (stepInputEncoding State unitBitEncoding)
      Row := numericMapReachRoundProgram.comp state
  exact (tables.fanout next).transport
    numericMapReachMarkerStep (fun _ => rfl)

/-- `numericMapReachMarkerStepProgram` computes `numericMapReachMarkerStep`. -/
@[simp] theorem numericMapReachMarkerStepProgram_run
    (state : (List ℕ × List ℕ) × List ℕ)
    (marker : Unit) :
    numericMapReachMarkerStepProgram.run (state, marker) =
      numericMapReachMarkerStep (state, marker) := rfl

private theorem numericMapLookup_mem_or_zero
    (table : List ℕ) (index : ℕ) :
    table[index]?.getD 0 ∈ table ∨
      table[index]?.getD 0 = 0 := by
  cases h : table[index]? with
  | none => simp
  | some value =>
      exact Or.inl (by simpa [h] using List.mem_of_getElem? h)

/-- Every prefix state keeps the same two tables, and every reached
number belongs to the fixed finite pool of initially reached numbers,
table entries, and zero. The reached-row length never exceeds that pool. -/
theorem numeric_map_reach_prefix_invariant
    (rotation pairing initial : List ℕ)
    (markers : List Unit) :
    let result := stateAfter numericMapReachMarkerStep
      ((rotation, pairing), initial) markers
    result.1 = (rotation, pairing) ∧
      (∀ value ∈ result.2,
        value ∈ initial ∨ value ∈ rotation ∨
          value ∈ pairing ∨ value = 0) ∧
      result.2.length ≤
        (initial ++ rotation ++ pairing ++ [0]).length := by
  induction markers using List.reverseRecOn with
  | nil =>
      simp only [stateAfter_nil, true_and]
      constructor
      · intro value hvalue
        exact Or.inl hvalue
      · simp
  | append_singleton consumed marker ih =>
      rw [stateAfter_append_singleton]
      let previous := stateAfter numericMapReachMarkerStep
        ((rotation, pairing), initial) consumed
      rcases ih with ⟨htables, hmembers, hlength⟩
      have hnextMembers :
          ∀ value ∈
            numericMapReachRoundProgram.run
              ((rotation, pairing), previous.2),
            value ∈ initial ∨ value ∈ rotation ∨
              value ∈ pairing ∨ value = 0 := by
        intro value hvalue
        rcases (mem_numericMapReachRoundProgram_run
          rotation pairing previous.2 value).mp hvalue with
          hprevious | hrotation | hpairing
        · exact hmembers value hprevious
        · rcases hrotation with ⟨index, hindex, rfl⟩
          rcases numericMapLookup_mem_or_zero rotation index with
            hentry | hzero
          · exact Or.inr (Or.inl hentry)
          · exact Or.inr (Or.inr (Or.inr hzero))
        · rcases hpairing with ⟨index, hindex, rfl⟩
          rcases numericMapLookup_mem_or_zero pairing index with
            hentry | hzero
          · exact Or.inr (Or.inr (Or.inl hentry))
          · exact Or.inr (Or.inr (Or.inr hzero))
      have hnextLength :
          (numericMapReachRoundProgram.run
              ((rotation, pairing), previous.2)).length ≤
            (initial ++ rotation ++ pairing ++ [0]).length := by
        apply List.Nodup.length_le_of_subset
          (numericMapReachRoundProgram_run_nodup
            rotation pairing previous.2)
        intro value hvalue
        rcases hnextMembers value hvalue with
          hentry | hentry | hentry | hzero
        · simp [hentry]
        · simp [hentry]
        · simp [hentry]
        · simp [hzero]
      change previous.1 = (rotation, pairing) ∧
        (∀ value ∈ numericMapReachRoundProgram.run previous,
          value ∈ initial ∨ value ∈ rotation ∨
            value ∈ pairing ∨ value = 0) ∧
        (numericMapReachRoundProgram.run previous).length ≤
          (initial ++ rotation ++ pairing ++ [0]).length
      have hp : previous = ((rotation, pairing), previous.2) :=
        Prod.ext htables rfl
      rw [hp]
      exact ⟨rfl, hnextMembers, hnextLength⟩

/-- The pool of all values that can ever occur has length at most the
encoded size of the initial structured state. -/
private theorem numericMapReachPool_length_le_stateSize
    (rotation pairing initial : List ℕ) :
    (initial ++ rotation ++ pairing ++ [0]).length ≤
      State.size ((rotation, pairing), initial) := by
  have hi := length_le_listBitEncodingSize N initial
  have hr := length_le_listBitEncodingSize N rotation
  have hp := length_le_listBitEncodingSize N pairing
  change initial.length ≤ Row.size initial at hi
  change rotation.length ≤ Row.size rotation at hr
  change pairing.length ≤ Row.size pairing at hp
  simp only [List.length_append, List.length_singleton,
    State, Tables, prodBitEncoding_size] at ⊢
  omega

/-- One source-table or initial-row value has at most the public state
bit length. The default zero also satisfies the same bound. -/
private theorem numericMapReachValue_size_le_stateSize
    (rotation pairing initial : List ℕ) (value : ℕ)
    (hvalue : value ∈ initial ∨ value ∈ rotation ∨
      value ∈ pairing ∨ value = 0) :
    N.size value ≤ State.size ((rotation, pairing), initial) := by
  rcases hvalue with hi | hr | hp | rfl
  · have hsize := elementSize_le_listBitEncodingSize N hi
    change N.size value ≤ Row.size initial at hsize
    simp only [State, Tables, prodBitEncoding_size] at ⊢
    omega
  · have hsize := elementSize_le_listBitEncodingSize N hr
    change N.size value ≤ Row.size rotation at hsize
    simp only [State, Tables, prodBitEncoding_size] at ⊢
    omega
  · have hsize := elementSize_le_listBitEncodingSize N hp
    change N.size value ≤ Row.size pairing at hsize
    simp only [State, Tables, prodBitEncoding_size] at ⊢
    omega
  · have hzero : N.size 0 = 0 := natBitEncoding_size_eq_natSize 0
    rw [hzero]
    omega

/-- Quadratic encoded-state envelope for every physically present prefix
of an arbitrary marker list. In particular, the threaded list host may
iterate this closure without an uncharged explosion in intermediate size. -/
theorem numericMapReachMarkerStep_prefixBound :
    IntermediateStateSizeBound State unitBitEncoding
      numericMapReachMarkerStep (monomialMajorant 8 2) := by
  intro initial entries consumed remaining hsplit
  rcases initial with ⟨⟨rotation, pairing⟩, reached⟩
  let result := stateAfter numericMapReachMarkerStep
    ((rotation, pairing), reached) consumed
  have hinvariant :=
    numeric_map_reach_prefix_invariant rotation pairing reached consumed
  change result.1 = (rotation, pairing) ∧
    (∀ value ∈ result.2,
      value ∈ reached ∨ value ∈ rotation ∨
        value ∈ pairing ∨ value = 0) ∧
    result.2.length ≤
      (reached ++ rotation ++ pairing ++ [0]).length at hinvariant
  rcases hinvariant with ⟨htables, hmembers, hlength⟩
  let size := State.size ((rotation, pairing), reached)
  have hcount : result.2.length ≤ size :=
    hlength.trans
      (numericMapReachPool_length_le_stateSize
        rotation pairing reached)
  have hentries : ∀ value ∈ result.2,
      N.size value ≤ size := by
    intro value hvalue
    exact numericMapReachValue_size_le_stateSize
      rotation pairing reached value (hmembers value hvalue)
  have hrow := listBitEncoding_size_le N result.2 size hentries
  have htableSize :
      2 * Tables.size (rotation, pairing) + 1 ≤ size := by
    dsimp only [size]
    simp only [State, prodBitEncoding_size]
    omega
  have hresult : State.size result ≤
      8 * (size + 1) ^ 2 := by
    have hmul := Nat.mul_le_mul_right (size + 1) hcount
    have hfirst : State.size result =
        2 * Tables.size (rotation, pairing) + 1 +
          Row.size result.2 := by
      simp only [State, prodBitEncoding_size]
      rw [htables]
    rw [hfirst]
    nlinarith
  have hinput : size ≤
      (inputEncoding State unitBitEncoding).size
        (((rotation, pairing), reached), entries) := by
    change size ≤
      (prodBitEncoding State (listBitEncoding unitBitEncoding)).size
        (((rotation, pairing), reached), entries)
    rw [prodBitEncoding_size]
    change State.size ((rotation, pairing), reached) ≤
      2 * State.size ((rotation, pairing), reached) + 1 +
        (listBitEncoding unitBitEncoding).size entries
    omega
  calc
    State.size result ≤ 8 * (size + 1) ^ 2 := hresult
    _ ≤ 8 *
        ((inputEncoding State unitBitEncoding).size
          (((rotation, pairing), reached), entries) + 1) ^ 2 := by
          exact Nat.mul_le_mul_left 8
            (Nat.pow_le_pow_left (Nat.add_le_add_right hinput 1) 2)
    _ = (monomialMajorant 8 2).eval
        ((inputEncoding State unitBitEncoding).size
          (((rotation, pairing), reached), entries)) := by
          simp only [monomialMajorant_eval]

/-- A standard polynomial-time two-tape machine for any explicitly
provided number of complete reachability rounds. -/
noncomputable def numericMapReachFoldProgram :
    Program
      ((((List ℕ × List ℕ) × List ℕ) × List Unit))
      ((List ℕ × List ℕ) × List ℕ)
      (inputEncoding State unitBitEncoding) State :=
  threadedListFold State unitBitEncoding
    numericMapReachMarkerStepProgram 8 2
    numericMapReachMarkerStep_prefixBound

/-- `numericMapReachFoldProgram` iterates its step over the given list. -/
@[simp] theorem numericMapReachFoldProgram_run
    (state : (List ℕ × List ℕ) × List ℕ)
    (markers : List Unit) :
    numericMapReachFoldProgram.run (state, markers) =
      stateAfter numericMapReachMarkerStep state markers := rfl

end SymPlGH.Bridge
