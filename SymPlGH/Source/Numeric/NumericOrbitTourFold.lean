module

public import SymPlGH.Source.Numeric.NumericOrbitTourStep
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic

/-!
# Source-paid numeric orbit-tour fold

The tour state keeps its complete successor table, one current dart,
and a visited prefix. Each marker adds exactly one visited entry. A
quadratic encoded-state bound will register the finite marker fold as
a standard TM2, including malformed numeric successor tables.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericOrbitTourFold.N := natBitEncoding
open NumericOrbitTourFold
abbrev NumericOrbitTourFold.LN := listBitEncoding N
abbrev NumericOrbitTourFold.StateEncoding := prodBitEncoding LN (prodBitEncoding N LN)

/-- Every prefix retains the table, extends the visited list by the
number of physical markers, and keeps all numeric payload sizes
within the larger initial table/current/visited bound. -/
theorem numericOrbitTour_prefix_invariant
    (table visited : List ℕ) (current bound : ℕ)
    (markers : List Unit)
    (htable : LN.size table ≤ bound)
    (hcurrent : N.size current ≤ bound)
    (hvisited : ∀ value ∈ visited,
      N.size value ≤ bound) :
    let result := stateAfter numericOrbitTourStep
      (table, (current, visited)) markers
    result.1 = table ∧
      result.2.2.length = visited.length + markers.length ∧
      N.size result.2.1 ≤ bound ∧
      (∀ value ∈ result.2.2,
        N.size value ≤ bound) := by
  induction markers generalizing current visited with
  | nil =>
      change table = table ∧
        visited.length = visited.length + 0 ∧
        N.size current ≤ bound ∧
        (∀ value ∈ visited, N.size value ≤ bound)
      exact ⟨rfl, by omega, hcurrent, hvisited⟩
  | cons marker rest ih =>
      let next := table[current]?.getD 0
      have hnext : N.size next ≤ bound :=
        (SymPlGH.Algorithm.Pfaffian.numericOrbitLookup_size_le
          table current).trans htable
      have hvisited' : ∀ value ∈ visited ++ [current],
          N.size value ≤ bound := by
        intro value hmem
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact hvisited value hmem
        · have hvalue : value = current := by simpa using hmem
          subst value
          exact hcurrent
      have htail := ih (visited ++ [current]) next
        hnext hvisited'
      simp only [stateAfter, List.foldl_cons,
        numericOrbitTourStep] at htail ⊢
      dsimp [next] at htail
      rcases htail with ⟨htable', hlength, hcurrent', hvisited''⟩
      refine ⟨htable', ?_, hcurrent', hvisited''⟩
      simp only [List.length_append, List.length_cons,
        List.length_nil] at hlength ⊢
      omega

/-- Every intermediate tour state has quadratic bit size in the
complete public state-plus-marker input. The bound is uniform over
malformed successor tables and arbitrary initial visited rows. -/
theorem numericOrbitTourStep_prefixBound :
    IntermediateStateSizeBound
      StateEncoding unitBitEncoding numericOrbitTourStep
      (monomialMajorant 8 2) := by
  intro initial entries consumed remaining hsplit
  rcases initial with ⟨table, current, visited⟩
  let W := (inputEncoding StateEncoding unitBitEncoding).size
    ((table, (current, visited)), entries)
  let result := stateAfter numericOrbitTourStep
    (table, (current, visited)) consumed
  have hW : W =
      2 * (2 * LN.size table + 1 +
        (2 * N.size current + 1 + LN.size visited)) + 1 +
          (listBitEncoding unitBitEncoding).size entries := by
    simp [W, StateEncoding,
      prodBitEncoding_size]
  have htable : LN.size table ≤ W := by omega
  have hcurrent : N.size current ≤ W := by omega
  have hvisitedSize : LN.size visited ≤ W := by omega
  have hentriesSize :
      (listBitEncoding unitBitEncoding).size entries ≤ W := by omega
  have hentriesLength : entries.length ≤ W :=
    (length_le_listBitEncodingSize unitBitEncoding entries).trans
      hentriesSize
  have hvisitedLength : visited.length ≤ W :=
    (length_le_listBitEncodingSize N visited).trans hvisitedSize
  have hconsumed : consumed.length ≤ W := by
    have hlength : consumed.length ≤ entries.length := by
      rw [hsplit]
      simp
    omega
  have hvisited : ∀ value ∈ visited, N.size value ≤ W := by
    intro value hmem
    exact (elementSize_le_listBitEncodingSize N hmem).trans
      hvisitedSize
  have hinvariant := numericOrbitTour_prefix_invariant
    table visited current W consumed htable hcurrent hvisited
  change result.1 = table ∧
    result.2.2.length = visited.length + consumed.length ∧
    N.size result.2.1 ≤ W ∧
    (∀ value ∈ result.2.2, N.size value ≤ W) at hinvariant
  rcases hinvariant with ⟨htableResult, hlength, hcurrentResult,
    hvisitedResult⟩
  have hresultLength : result.2.2.length ≤ 2 * W := by omega
  have hresultRow : LN.size result.2.2 ≤
      2 * (result.2.2.length * (W + 1) + 1) :=
    listBitEncoding_size_le N result.2.2 W hvisitedResult
  have hproduct : result.2.2.length * (W + 1) ≤
      2 * W * (W + 1) :=
    Nat.mul_le_mul_right (W + 1) hresultLength
  have hresultRowBound : LN.size result.2.2 ≤
      2 * (2 * W * (W + 1) + 1) := by omega
  have hresultSize : StateEncoding.size result =
      2 * LN.size result.1 + 1 +
        (2 * N.size result.2.1 + 1 +
          LN.size result.2.2) := by
    simp [StateEncoding, prodBitEncoding_size]
  rw [htableResult] at hresultSize
  rw [monomialMajorant_eval]
  nlinarith

/-- The whole orbit-tour fold is a standard polynomial-time TM2.
Its number of rounds is paid by actual framed unit markers. -/
noncomputable def numericOrbitTourFoldProgram :
    Program ((List ℕ × (ℕ × List ℕ)) × List Unit)
      (List ℕ × (ℕ × List ℕ))
      (inputEncoding StateEncoding unitBitEncoding)
      StateEncoding :=
  threadedListFold StateEncoding unitBitEncoding
    numericOrbitTourStepProgram 8 2 numericOrbitTourStep_prefixBound

/-- Running `numericOrbitTourFoldProgram` on `(state, markers)` returns `stateAfter
    numericOrbitTourStep state markers`. -/
@[simp] theorem numericOrbitTourFoldProgram_run
    (state : List ℕ × (ℕ × List ℕ))
    (markers : List Unit) :
    numericOrbitTourFoldProgram.run (state, markers) =
      stateAfter numericOrbitTourStep state markers := rfl

end SymPlGH.Source
