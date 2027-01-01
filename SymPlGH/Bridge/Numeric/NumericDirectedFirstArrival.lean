module

public import SymPlGH.Bridge.Numeric.NumericDirectedFiniteRounds

/-!
# First-arrival ranks in finite directed closure

The first round in which a target enters the finite closure is a rank.
Every reached nonroot target has an incoming edge from a vertex of
strictly smaller rank. The source and target are finite numeric IDs;
the printed crossing-dart row supplies physical witnesses separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- A vertex reached after some rounds is still reached after one more round. -/
theorem numericDirectedFiniteReachedAt_mono_step
    {count : ℕ} (edges : List (ℕ × ℕ))
    (start target : Fin count) (rounds : ℕ)
    (hmember : target ∈
      numericDirectedFiniteReachedAt edges start rounds) :
    target ∈ numericDirectedFiniteReachedAt
      edges start (rounds + 1) := by
  rw [numericDirectedFiniteReachedAt_succ]
  exact (mem_numericDirectedFiniteRound_iff _ _ _).mpr
    (Or.inl hmember)

/-- Reached vertices stay reached in later rounds. -/
theorem numericDirectedFiniteReachedAt_mono
    {count : ℕ} (edges : List (ℕ × ℕ))
    (start target : Fin count)
    {first second : ℕ} (hrounds : first ≤ second)
    (hmember : target ∈
      numericDirectedFiniteReachedAt edges start first) :
    target ∈ numericDirectedFiniteReachedAt
      edges start second := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hrounds
  clear hrounds
  induction extra with
  | zero => simpa using hmember
  | succ extra ih =>
      simpa only [Nat.add_succ] using
        numericDirectedFiniteReachedAt_mono_step
          edges start target (first + extra) ih

/-- An unreachable finite number receives the sentinel rank
`count + 1`; a reachable one receives its least closure round. -/
noncomputable def numericDirectedFirstArrival
    {count : ℕ} (edges : List (ℕ × ℕ))
    (start target : Fin count) : ℕ :=
  if hreach : target ∈
      numericDirectedFiniteReachedAt edges start count then
    Nat.find (show ∃ rounds : ℕ,
      target ∈ numericDirectedFiniteReachedAt edges start rounds from
        ⟨count, hreach⟩)
  else count + 1

/-- The first arrival round is at most the number of vertices. -/
theorem numericDirectedFirstArrival_le_count
    {count : ℕ} (edges : List (ℕ × ℕ))
    (start target : Fin count)
    (hreach : target ∈
      numericDirectedFiniteReachedAt edges start count) :
    numericDirectedFirstArrival edges start target ≤ count := by
  simp only [numericDirectedFirstArrival, dite_eq_left hreach]
  exact Nat.find_le hreach

/-- A reachable vertex is reached at its first arrival round. -/
theorem numericDirectedFirstArrival_mem
    {count : ℕ} (edges : List (ℕ × ℕ))
    (start target : Fin count)
    (hreach : target ∈
      numericDirectedFiniteReachedAt edges start count) :
    target ∈ numericDirectedFiniteReachedAt edges start
      (numericDirectedFirstArrival edges start target) := by
  simp only [numericDirectedFirstArrival, dite_eq_left hreach]
  exact Nat.find_spec
    (show ∃ rounds : ℕ,
      target ∈ numericDirectedFiniteReachedAt edges start rounds from
        ⟨count, hreach⟩)

/-- The first arrival round is at most any round in which the vertex is reached. -/
theorem numericDirectedFirstArrival_le_of_mem
    {count : ℕ} (edges : List (ℕ × ℕ))
    (start target : Fin count) (rounds : ℕ)
    (hrounds : rounds ≤ count)
    (hmember : target ∈
      numericDirectedFiniteReachedAt edges start rounds) :
    numericDirectedFirstArrival edges start target ≤ rounds := by
  have hreach := numericDirectedFiniteReachedAt_mono
    edges start target hrounds hmember
  simp only [numericDirectedFirstArrival, dite_eq_left hreach]
  exact Nat.find_le hmember

/-- The start is reached at round zero. -/
theorem numericDirectedFirstArrival_start
    {count : ℕ} (edges : List (ℕ × ℕ))
    (start : Fin count) :
    numericDirectedFirstArrival edges start start = 0 := by
  have hzero : start ∈
      numericDirectedFiniteReachedAt edges start 0 := by
    simp [numericDirectedFiniteReachedAt_zero]
  have hle := numericDirectedFirstArrival_le_of_mem
    edges start start 0 (Nat.zero_le _) hzero
  omega

/-- A nonroot face first reached in round `r + 1` has an incoming
edge from a face already reached by round `r`. -/
theorem numericDirectedFirstArrival_parent
    {count : ℕ} (edges : List (ℕ × ℕ))
    (start target : Fin count)
    (hreach : target ∈
      numericDirectedFiniteReachedAt edges start count)
    (hne : target ≠ start) :
    ∃ source : Fin count,
      NumericDirectedStep edges source.val target.val ∧
        numericDirectedFirstArrival edges start source <
          numericDirectedFirstArrival edges start target := by
  let rank := numericDirectedFirstArrival edges start target
  have hpositive : 0 < rank := by
    by_contra hnot
    have hzero : rank = 0 := by omega
    have hmember := numericDirectedFirstArrival_mem
      edges start target hreach
    change target ∈ numericDirectedFiniteReachedAt edges start rank
      at hmember
    rw [hzero, numericDirectedFiniteReachedAt_zero] at hmember
    exact hne (Finset.mem_singleton.mp hmember)
  obtain ⟨prior, hrank⟩ : ∃ prior, rank = prior + 1 := by
    exact ⟨rank - 1, by omega⟩
  have hle : prior + 1 ≤ count := by
    have hbound := numericDirectedFirstArrival_le_count
      edges start target hreach
    omega
  have hmember : target ∈
      numericDirectedFiniteReachedAt edges start (prior + 1) := by
    rw [← hrank]
    exact numericDirectedFirstArrival_mem edges start target hreach
  have hnotPrior : target ∉
      numericDirectedFiniteReachedAt edges start prior := by
    intro hprior
    have hminimal := numericDirectedFirstArrival_le_of_mem
      edges start target prior (by omega) hprior
    omega
  rw [numericDirectedFiniteReachedAt_succ,
    mem_numericDirectedFiniteRound_iff] at hmember
  rcases hmember with hprior | ⟨source, hsource, hedge⟩
  · exact (hnotPrior hprior).elim
  · refine ⟨source, hedge, ?_⟩
    have hsourceRank := numericDirectedFirstArrival_le_of_mem
      edges start source prior (by omega) hsource
    omega

end SymPlGH.Bridge
