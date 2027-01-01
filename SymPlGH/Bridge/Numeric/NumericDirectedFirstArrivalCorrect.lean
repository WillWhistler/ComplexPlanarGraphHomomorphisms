module

public import SymPlGH.Bridge.Numeric.NumericDirectedFirstArrivalProgram
public import SymPlGH.Bridge.Numeric.NumericDirectedFirstArrival
public import Mathlib.Tactic

/-!
# Correctness of the costed first-arrival rank

The machine scans every marker prefix. On a finite carrier, when the
marker count equals the carrier size, its numeric first-success index
agrees with the least finite closure round. This includes unreachable
targets, which receive the common sentinel rank.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- The first arrival program computes the first arrival round. -/
theorem numericDirectedFirstArrivalProgram_eq
    {count : ℕ} (edges : List (ℕ × ℕ))
    (hvalid : ∀ edge ∈ edges,
      edge.1 < count ∧ edge.2 < count)
    (start target : Fin count) (markers : List Unit)
    (hmarkers : markers.length = count) :
    numericDirectedFirstArrivalProgram.run
      (((edges, start.val), target.val), markers) =
        numericDirectedFirstArrival edges start target := by
  rw [numericDirectedFirstArrivalProgram_run]
  let flags := (List.range (count + 1)).map fun rounds =>
    decide (target.val ∈ numericDirectedReachedAt
      edges start.val rounds)
  have hflagsLength : flags.length = count + 1 := by
    simp [flags]
  have hflag (rounds : ℕ) (hrounds : rounds ≤ count) :
      flags[rounds]'(by omega) =
        decide (target.val ∈ numericDirectedReachedAt
          edges start.val rounds) := by
    simp [flags]
  have hconverted (rounds : ℕ) :
      target.val ∈ numericDirectedReachedAt
          edges start.val rounds ↔
        target ∈ numericDirectedFiniteReachedAt
          edges start rounds :=
    numericDirectedReachedAt_mem_iff_finite
      edges hvalid start target rounds
  rw [hmarkers]
  change flags.idxOf true = _
  by_cases hreach : target ∈
      numericDirectedFiniteReachedAt edges start count
  · have hcount : flags[count]'(by omega) = true := by
      rw [hflag count (le_refl _)]
      simp [(hconverted count).mpr hreach]
    have hmem : true ∈ flags :=
      List.mem_iff_getElem.mpr
        ⟨count, by omega, hcount⟩
    have hindexLt : flags.idxOf true < flags.length :=
      List.idxOf_lt_length_iff.mpr hmem
    have hindexLe : flags.idxOf true ≤ count := by omega
    have hindex : target ∈ numericDirectedFiniteReachedAt
        edges start (flags.idxOf true) := by
      have hflagIndex : flags[flags.idxOf true] = true :=
        List.getElem_idxOf hindexLt
      rw [hflag (flags.idxOf true) hindexLe] at hflagIndex
      exact (hconverted _).mp (of_decide_eq_true hflagIndex)
    have hminimal (rounds : ℕ) (hrounds : rounds < flags.idxOf true) :
        target ∉ numericDirectedFiniteReachedAt
          edges start rounds := by
      intro hround
      have hroundsLe : rounds ≤ count := by omega
      have hflagRound : flags[rounds]'(by omega) = true := by
        rw [hflag rounds hroundsLe]
        simp [(hconverted rounds).mpr hround]
      have htaken : true ∈ flags.take (flags.idxOf true) := by
        apply List.mem_iff_getElem.mpr
        refine ⟨rounds, ?_, ?_⟩
        · simp only [List.length_take]
          omega
        · rw [List.getElem_take]
          exact hflagRound
      have hcontradiction :=
        (List.mem_take_iff_idxOf_lt hmem).mp htaken
      omega
    simp only [numericDirectedFirstArrival, dite_eq_left hreach]
    exact (Nat.find_eq_iff
      (show ∃ rounds : ℕ,
        target ∈ numericDirectedFiniteReachedAt
          edges start rounds from ⟨count, hreach⟩)).mpr
        ⟨hindex, hminimal⟩ |>.symm
  · have hnotMem : true ∉ flags := by
      intro hmem
      obtain ⟨rounds, hrounds, hflagRound⟩ :=
        List.mem_iff_getElem.mp hmem
      have hroundsLe : rounds ≤ count := by omega
      rw [hflag rounds hroundsLe] at hflagRound
      have hreachRound : target ∈
          numericDirectedFiniteReachedAt edges start rounds :=
        (hconverted rounds).mp (of_decide_eq_true hflagRound)
      exact hreach (numericDirectedFiniteReachedAt_mono
        edges start target hroundsLe hreachRound)
    simp only [numericDirectedFirstArrival, dite_eq_right hreach]
    rw [List.idxOf_of_notMem hnotMem, hflagsLength, ← hmarkers]

end SymPlGH.Bridge
