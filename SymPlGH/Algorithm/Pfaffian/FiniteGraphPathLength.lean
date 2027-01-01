module

public import SymPlGH.Algorithm.Pfaffian.FiniteGraphComponentPathSolver

/-!
# Size bounds for bounded path certificates

Each path-search round adds at most one edge to a newly discovered
vertex's certificate. Thus every returned path has length at most the
number of rounds, and every path to a selected component root has
length at most the number of vertices. These are structural bounds on
the finite Lean algorithm; encoded TM2 time bounds are separate.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

universe u v
variable {V : Type u} {E : Type v}
variable {source target : E → V}

/-- Number of traversed labelled edges in a certified walk. -/
def EdgeWalk.length :
    {first last : V} → EdgeWalk source target first last → ℕ
  | _, _, .nil _ => 0
  | _, _, .snoc previous _ _ => previous.length + 1

/-- Concatenating walks adds their edge counts. -/
theorem EdgeWalk.length_append {first middle last : V}
    (before : EdgeWalk source target first middle)
    (after : EdgeWalk source target middle last) :
    (before.append after).length = before.length + after.length := by
  induction after with
  | nil => simp [EdgeWalk.append, EdgeWalk.length]
  | snoc previous row connects ih =>
      simp [EdgeWalk.append, EdgeWalk.length, ih, Nat.add_assoc]

/-- Reversing a walk preserves its edge count. -/
theorem EdgeWalk.length_reverse {first last : V}
    (walk : EdgeWalk source target first last) :
    walk.reverse.length = walk.length := by
  induction walk with
  | nil => simp [EdgeWalk.reverse, EdgeWalk.length]
  | @snoc middle final previous row connects ih =>
      simp [EdgeWalk.reverse, EdgeWalk.length,
        EdgeWalk.length_append, ih, Nat.add_comm]

/-- Any single-edge candidate extends a previously reached path by
exactly one edge. -/
theorem edgePathCandidate_length_le
    [DecidableEq V]
    (source target : E → V) (root : V)
    (table : PathTable source target root)
    (rounds : ℕ)
    (hshort : ∀ vertex walk, table vertex = some walk →
      walk.length ≤ rounds)
    (vertex : V) (row : E)
    (walk : EdgeWalk source target root vertex)
    (hcandidate : edgePathCandidate source target root table
      vertex row = some walk) :
    walk.length ≤ rounds + 1 := by
  unfold edgePathCandidate at hcandidate
  split_ifs at hcandidate with htarget hsource
  · cases hnear : table (source row) with
    | none => simp [hnear] at hcandidate
    | some previous =>
        simp [hnear] at hcandidate
        cases hcandidate
        simpa [EdgeWalk.length] using Nat.add_le_add_right
          (hshort (source row) previous hnear) 1
  · cases hnear : table (target row) with
    | none => simp [hnear] at hcandidate
    | some previous =>
        simp [hnear] at hcandidate
        cases hcandidate
        simpa [EdgeWalk.length] using Nat.add_le_add_right
          (hshort (target row) previous hnear) 1

/-- One scan preserves old certificate lengths and adds one edge to
newly found certificates. -/
theorem pathTableRound_length_le
    [DecidableEq V]
    (source target : E → V) (rows : List E) (root : V)
    (table : PathTable source target root) (rounds : ℕ)
    (hshort : ∀ vertex walk, table vertex = some walk →
      walk.length ≤ rounds)
    (vertex : V) (walk : EdgeWalk source target root vertex)
    (hround : pathTableRound source target rows root table vertex =
      some walk) :
    walk.length ≤ rounds + 1 := by
  cases hcurrent : table vertex with
  | some previous =>
      have hpreserve := pathTableRound_preserves source target
        rows root table vertex previous hcurrent
      rw [hpreserve] at hround
      have hshortPrevious := hshort vertex previous hcurrent
      cases hround
      exact hshortPrevious.trans (Nat.le_succ _)
  | none =>
      have hfound : List.findSome?
          (edgePathCandidate source target root table vertex)
          rows = some walk := by
        simpa [pathTableRound, hcurrent] using hround
      obtain ⟨beforeRows, row, afterRows, _, hcandidate, _⟩ :=
        List.findSome?_eq_some_iff.mp hfound
      exact edgePathCandidate_length_le source target root
        table rounds hshort vertex row walk hcandidate

/-- Initially every stored path has zero edges. -/
theorem initialPathTable_length_zero
    [DecidableEq V]
    (source target : E → V) (root vertex : V)
    (walk : EdgeWalk source target root vertex)
    (hwalk : initialPathTable source target root vertex =
      some walk) :
    walk.length = 0 := by
  by_cases hvertex : vertex = root
  · subst vertex
    simp [initialPathTable] at hwalk
    cases hwalk
    simp [EdgeWalk.length]
  · simp [initialPathTable, hvertex] at hwalk

/-- A path found after `rounds` scans uses at most that many edges. -/
theorem pathTableAt_length_le_rounds
    [DecidableEq V]
    (source target : E → V) (rows : List E) (root : V)
    (rounds : ℕ) (vertex : V)
    (walk : EdgeWalk source target root vertex)
    (hwalk : pathTableAt source target rows root rounds vertex =
      some walk) :
    walk.length ≤ rounds := by
  induction rounds generalizing vertex walk with
  | zero =>
      exact (initialPathTable_length_zero source target root
        vertex walk hwalk).le
  | succ previous ih =>
      rw [pathTableAt_succ] at hwalk
      exact pathTableRound_length_le source target rows root
        (pathTableAt source target rows root previous) previous
        (fun vertex walk hpath => ih vertex walk hpath)
          vertex walk hwalk

end SymPlGH.Algorithm.Pfaffian
