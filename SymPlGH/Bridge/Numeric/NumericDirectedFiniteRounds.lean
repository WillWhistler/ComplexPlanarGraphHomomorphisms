module

public import SymPlGH.Bridge.Numeric.NumericDirectedReachabilityCorrect
public import Mathlib.Tactic

/-!
# Finite closure for a printed directed edge row

The numeric list machine and a finite typed closure have identical
membership at every round when all printed edge endpoints lie in the
finite carrier. This is the bridge for a source-paid round bound.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical

/-- One semantic closure round on a finite carrier. -/
noncomputable def numericDirectedFiniteRound
    {count : ℕ} (edges : List (ℕ × ℕ))
    (reached : Finset (Fin count)) : Finset (Fin count) :=
  reached ∪ reached.biUnion fun source =>
    Finset.univ.filter fun target =>
      NumericDirectedStep edges source.val target.val

/-- After one reachability round, a vertex is reached exactly when it was already reached or some
    reached vertex has a directed edge to it. -/
theorem mem_numericDirectedFiniteRound_iff
    {count : ℕ} (edges : List (ℕ × ℕ))
    (reached : Finset (Fin count)) (target : Fin count) :
    target ∈ numericDirectedFiniteRound edges reached ↔
      target ∈ reached ∨
        ∃ source ∈ reached,
          NumericDirectedStep edges source.val target.val := by
  simp [numericDirectedFiniteRound]

/-- Finite semantic closure after exactly `rounds` scans. -/
noncomputable def numericDirectedFiniteReachedAt
    {count : ℕ} (edges : List (ℕ × ℕ))
    (start : Fin count) (rounds : ℕ) : Finset (Fin count) :=
  (numericDirectedFiniteRound edges)^[rounds] {start}

/-- After zero rounds only the start is reached. -/
theorem numericDirectedFiniteReachedAt_zero
    {count : ℕ} (edges : List (ℕ × ℕ))
    (start : Fin count) :
    numericDirectedFiniteReachedAt edges start 0 = {start} := rfl

/-- The vertices reached after `rounds + 1` rounds are one round applied to those reached after
    `rounds` rounds. -/
theorem numericDirectedFiniteReachedAt_succ
    {count : ℕ} (edges : List (ℕ × ℕ))
    (start : Fin count) (rounds : ℕ) :
    numericDirectedFiniteReachedAt edges start (rounds + 1) =
      numericDirectedFiniteRound edges
        (numericDirectedFiniteReachedAt edges start rounds) := by
  simp only [numericDirectedFiniteReachedAt,
    Function.iterate_succ_apply']

/-- For bounded input edges, the standard-TM2 reached row and the
finite semantic closure have the same typed members at every round. -/
theorem numericDirectedReachedAt_mem_iff_finite
    {count : ℕ} (edges : List (ℕ × ℕ))
    (hvalid : ∀ edge ∈ edges,
      edge.1 < count ∧ edge.2 < count)
    (start target : Fin count) (rounds : ℕ) :
    target.val ∈ numericDirectedReachedAt
        edges start.val rounds ↔
      target ∈ numericDirectedFiniteReachedAt
        edges start rounds := by
  induction rounds generalizing target with
  | zero =>
      simp only [numericDirectedReachedAt_zero,
        numericDirectedFiniteReachedAt_zero,
        List.mem_singleton, Finset.mem_singleton]
      exact ⟨Fin.ext, fun h => congrArg Fin.val h⟩
  | succ rounds ih =>
      rw [numericDirectedReachedAt_succ,
        numericDirectedFiniteReachedAt_succ,
        mem_numericDirectedReachRoundProgram_run,
        mem_numericDirectedFiniteRound_iff]
      constructor
      · rintro (hprior | ⟨edge, hedge, hsource, htarget⟩)
        · exact Or.inl ((ih target).mp hprior)
        · let source : Fin count := ⟨edge.1, (hvalid edge hedge).1⟩
          right
          refine ⟨source, ?_, ?_⟩
          · exact (ih source).mp hsource
          · change (source.val, target.val) ∈ edges
            exact htarget ▸ hedge
      · rintro (hprior | ⟨source, hsource, hedge⟩)
        · exact Or.inl ((ih target).mpr hprior)
        · exact Or.inr
            ⟨(source.val, target.val), hedge,
              (ih source).mpr hsource, rfl⟩

/-- Once two consecutive finite closure sets agree, every later
consecutive pair agrees. -/
theorem numericDirectedFiniteReachedAt_eq_succ_of_eq
    {count : ℕ} (edges : List (ℕ × ℕ))
    (start : Fin count) {rounds : ℕ}
    (hequal : numericDirectedFiniteReachedAt edges start rounds =
      numericDirectedFiniteReachedAt edges start (rounds + 1))
    (shift : ℕ) :
    numericDirectedFiniteReachedAt edges start (rounds + shift) =
      numericDirectedFiniteReachedAt edges start
        (rounds + shift + 1) := by
  calc
    numericDirectedFiniteReachedAt edges start (rounds + shift) =
        (numericDirectedFiniteRound edges)^[shift]
          (numericDirectedFiniteReachedAt edges start rounds) := by
            simp only [numericDirectedFiniteReachedAt]
            rw [show rounds + shift = shift + rounds by omega,
              Function.iterate_add_apply]
    _ = (numericDirectedFiniteRound edges)^[shift]
          (numericDirectedFiniteReachedAt edges start
            (rounds + 1)) := congrArg _ hequal
    _ = numericDirectedFiniteReachedAt edges start
          (rounds + shift + 1) := by
            change (numericDirectedFiniteRound edges)^[shift]
                ((numericDirectedFiniteRound edges)^[rounds + 1]
                  {start}) =
              (numericDirectedFiniteRound edges)^[rounds + shift + 1]
                {start}
            rw [show rounds + shift + 1 =
              shift + (rounds + 1) by omega]
            exact (Function.iterate_add_apply
              (numericDirectedFiniteRound edges)
              shift (rounds + 1) {start}).symm

/-- A finite carrier has no strictly growing chain of closure sets
longer than its cardinality. The reached set is fixed after `count`
rounds, even if the printed relation contains loops. -/
theorem numericDirectedFiniteRound_fixed_after_count
    {count : ℕ} (edges : List (ℕ × ℕ))
    (start : Fin count) :
    numericDirectedFiniteRound edges
        (numericDirectedFiniteReachedAt edges start count) =
      numericDirectedFiniteReachedAt edges start count := by
  let reached : ℕ → Finset (Fin count) :=
    fun rounds => numericDirectedFiniteReachedAt edges start rounds
  have hstepSubset (rounds : ℕ) :
      reached rounds ⊆ reached (rounds + 1) := by
    rw [show reached (rounds + 1) =
      numericDirectedFiniteRound edges (reached rounds) by
        exact numericDirectedFiniteReachedAt_succ edges start rounds]
    intro target htarget
    exact (mem_numericDirectedFiniteRound_iff _ _ _).mpr
      (Or.inl htarget)
  by_contra hnotFixed
  have hlast : reached count ≠ reached (count + 1) := by
    intro hequal
    apply hnotFixed
    rw [show reached (count + 1) =
      numericDirectedFiniteRound edges (reached count) by
        exact numericDirectedFiniteReachedAt_succ edges start count] at hequal
    exact hequal.symm
  have hstrict : ∀ rounds, rounds ≤ count →
      reached rounds ⊂ reached (rounds + 1) := by
    intro rounds hrounds
    refine Finset.ssubset_iff_subset_ne.mpr
      ⟨hstepSubset rounds, ?_⟩
    intro hequal
    have hpersist :=
      numericDirectedFiniteReachedAt_eq_succ_of_eq
        edges start hequal (count - rounds)
    have hsum : rounds + (count - rounds) = count := by omega
    rw [hsum] at hpersist
    exact hlast hpersist
  have hcard : ∀ rounds, rounds ≤ count →
      rounds + 1 ≤ (reached rounds).card := by
    intro rounds hrounds
    induction rounds with
    | zero => simp [reached, numericDirectedFiniteReachedAt_zero]
    | succ rounds ih =>
        have hprev : rounds ≤ count := by omega
        have hlt := Finset.card_lt_card (hstrict rounds hprev)
        have hle := ih hprev
        omega
  have hlower := hcard count (le_refl _)
  have hupper : (reached count).card ≤ count := by
    simpa using Finset.card_le_univ (reached count)
  omega

/-- Every typed path is present after the carrier-size number of
finite closure rounds. -/
theorem numericDirectedFiniteReachedAt_complete
    {count : ℕ} (edges : List (ℕ × ℕ))
    (start target : Fin count)
    (hpath : Relation.ReflTransGen
      (fun source next : Fin count =>
        NumericDirectedStep edges source.val next.val)
      start target) :
    target ∈ numericDirectedFiniteReachedAt
      edges start count := by
  let reached := numericDirectedFiniteReachedAt edges start count
  have hfixed : numericDirectedFiniteRound edges reached = reached :=
    numericDirectedFiniteRound_fixed_after_count edges start
  have hstart : ∀ rounds,
      start ∈ numericDirectedFiniteReachedAt edges start rounds := by
    intro rounds
    induction rounds with
    | zero => simp [numericDirectedFiniteReachedAt_zero]
    | succ rounds ih =>
        rw [numericDirectedFiniteReachedAt_succ]
        exact (mem_numericDirectedFiniteRound_iff _ _ _).mpr
          (Or.inl ih)
  induction hpath with
  | refl => exact hstart count
  | @tail source target _ hedge ih =>
      have hnext : target ∈ numericDirectedFiniteRound edges reached :=
        (mem_numericDirectedFiniteRound_iff _ _ _).mpr
          (Or.inr ⟨source, ih, hedge⟩)
      rwa [hfixed] at hnext

/-- The standard-TM2 reached list contains every typed path after a
number of rounds equal to the finite carrier size. -/
theorem numericDirectedReachedAt_complete_of_finite
    {count : ℕ} (edges : List (ℕ × ℕ))
    (hvalid : ∀ edge ∈ edges,
      edge.1 < count ∧ edge.2 < count)
    (start target : Fin count)
    (hpath : Relation.ReflTransGen
      (fun source next : Fin count =>
        NumericDirectedStep edges source.val next.val)
      start target) :
    target.val ∈ numericDirectedReachedAt
      edges start.val count :=
  (numericDirectedReachedAt_mem_iff_finite
    edges hvalid start target count).mpr
      (numericDirectedFiniteReachedAt_complete
        edges start target hpath)

end SymPlGH.Bridge
