module

public import SymPlGH.Bridge.Numeric.NumericUndirectedReachabilityProgram
public import SymPlGH.Algorithm.Pfaffian.FiniteGraphPathLength

/-!
# Correctness of costed undirected reachability

For finite endpoint tables, the numeric standard-TM2 program reaches
exactly the vertices connected to its start. The completeness argument
uses the bounded certified-path theorem; the cost theorem uses
only the source-paid vertex frames and the prefix-state envelope.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The numeric endpoint row of a finite labelled multigraph. -/
def numericUndirectedEdgeRows {n m : ℕ}
    (source target : Fin m → Fin n) : List (ℕ × ℕ) :=
  (List.finRange m).map fun row =>
    ((source row).val, (target row).val)

/-- The edge rows are the endpoint pairs of the edges. -/
theorem mem_numericUndirectedEdgeRows {n m : ℕ}
    (source target : Fin m → Fin n)
    (pair : ℕ × ℕ) :
    pair ∈ numericUndirectedEdgeRows source target ↔
      ∃ row : Fin m,
        pair = ((source row).val, (target row).val) := by
  simp [numericUndirectedEdgeRows, List.mem_map, eq_comm]

/-- Literal row after a specified number of full incidence scans. -/
noncomputable def numericUndirectedReachedAt {n m : ℕ}
    (source target : Fin m → Fin n)
    (start : Fin n) (rounds : ℕ) : List ℕ :=
  (stateAfter numericUndirectedReachMarkerStep
    (numericUndirectedEdgeRows source target, [start.val])
    (List.replicate rounds ())).2

/-- After zero rounds only the start is reached. -/
@[simp] theorem numericUndirectedReachedAt_zero {n m : ℕ}
    (source target : Fin m → Fin n) (start : Fin n) :
    numericUndirectedReachedAt source target start 0 =
      [start.val] := rfl

/-- Each further round applies the reachability round. -/
theorem numericUndirectedReachedAt_succ {n m : ℕ}
    (source target : Fin m → Fin n)
    (start : Fin n) (rounds : ℕ) :
    numericUndirectedReachedAt source target start (rounds + 1) =
      numericUndirectedReachRoundProgram.run
        (numericUndirectedEdgeRows source target,
          numericUndirectedReachedAt source target start rounds) := by
  let previous := stateAfter numericUndirectedReachMarkerStep
    (numericUndirectedEdgeRows source target, [start.val])
    (List.replicate rounds ())
  have hfirst : previous.1 =
      numericUndirectedEdgeRows source target :=
    (numeric_undirected_reach_prefix_invariant
      (numericUndirectedEdgeRows source target) [start.val]
      (List.replicate rounds ())).1
  simp only [numericUndirectedReachedAt,
    List.replicate_succ', stateAfter_append_singleton]
  change (numericUndirectedReachMarkerStep
    (previous, ())).2 =
      numericUndirectedReachRoundProgram.run
        (numericUndirectedEdgeRows source target, previous.2)
  simp only [numericUndirectedReachMarkerStep]
  have hp : previous =
      (numericUndirectedEdgeRows source target, previous.2) :=
    Prod.ext hfirst rfl
  rw [hp]

/-- Every numeric value returned after any number of scans denotes a
valid finite vertex connected to the start by labelled edges. -/
theorem numericUndirectedReachedAt_sound {n m : ℕ}
    (source target : Fin m → Fin n)
    (start : Fin n) (rounds value : ℕ)
    (hvalue : value ∈
      numericUndirectedReachedAt source target start rounds) :
    ∃ vertex : Fin n, vertex.val = value ∧
      Relation.EqvGen (EndpointStep source target) start vertex := by
  induction rounds generalizing value with
  | zero =>
      have heq : value = start.val := by
        simpa only [numericUndirectedReachedAt_zero,
          List.mem_singleton] using hvalue
      exact ⟨start, heq.symm, Relation.EqvGen.refl _⟩
  | succ previous ih =>
      rw [show previous + 1 = Nat.succ previous from rfl,
        numericUndirectedReachedAt_succ] at hvalue
      rcases (mem_numericUndirectedReachRoundProgram_run
        (numericUndirectedEdgeRows source target)
        (numericUndirectedReachedAt source target start previous)
        value).mp hvalue with hprior | ⟨edge, hedge, hcase⟩
      · exact ih value hprior
      · obtain ⟨row, hrow⟩ :=
          (mem_numericUndirectedEdgeRows source target edge).mp hedge
        subst edge
        rcases hcase with ⟨hprior, htarget⟩ |
          ⟨hprior, hsource⟩
        · obtain ⟨old, hold, hconn⟩ :=
            ih (source row).val (by simpa using hprior)
          have hsame : old = source row :=
            Fin.val_injective hold
          subst old
          refine ⟨target row, htarget, ?_⟩
          exact Relation.EqvGen.trans _ _ _ hconn
            (Relation.EqvGen.rel _ _ ⟨row, rfl, rfl⟩)
        · obtain ⟨old, hold, hconn⟩ :=
            ih (target row).val (by simpa using hprior)
          have hsame : old = target row :=
            Fin.val_injective hold
          subst old
          refine ⟨source row, hsource, ?_⟩
          exact Relation.EqvGen.trans _ _ _ hconn
            ((Relation.EqvGen.rel _ _
              (show EndpointStep source target (source row)
                (target row) from ⟨row, rfl, rfl⟩)).symm)

/-- The start remains reached through every bounded scan. -/
theorem numericUndirectedReachedAt_start_mem {n m : ℕ}
    (source target : Fin m → Fin n)
    (start : Fin n) (rounds : ℕ) :
    start.val ∈ numericUndirectedReachedAt source target start rounds := by
  induction rounds with
  | zero => simp
  | succ previous ih =>
      rw [numericUndirectedReachedAt_succ]
      exact (mem_numericUndirectedReachRoundProgram_run _ _ _).mpr
        (Or.inl ih)

/-- A labelled walk of at most `rounds` edges has its endpoint in the
numeric reached row after that many scans. -/
theorem numericUndirectedReachedAt_mem_of_walk {n m : ℕ}
    (source target : Fin m → Fin n)
    {start finish : Fin n}
    (walk : EdgeWalk source target start finish)
    (rounds : ℕ) (hrounds : walk.length ≤ rounds) :
    finish.val ∈
      numericUndirectedReachedAt source target start rounds := by
  induction walk generalizing rounds with
  | nil =>
      exact numericUndirectedReachedAt_start_mem
        source target start rounds
  | @snoc middle finish previous row connects ih =>
      cases rounds with
      | zero =>
          simp [EdgeWalk.length] at hrounds
      | succ k =>
          have hprevious : previous.length ≤ k := by
            simp only [EdgeWalk.length] at hrounds
            omega
          have hmem := ih k hprevious
          rw [numericUndirectedReachedAt_succ]
          apply (mem_numericUndirectedReachRoundProgram_run _ _ _).mpr
          right
          refine ⟨((source row).val, (target row).val),
            (mem_numericUndirectedEdgeRows source target _).mpr
              ⟨row, rfl⟩, ?_⟩
          rcases connects with ⟨hsource, htarget⟩ |
            ⟨htarget, hsource⟩
          · exact Or.inl ⟨by simpa [hsource] using hmem,
              congrArg Fin.val htarget⟩
          · exact Or.inr ⟨by simpa [htarget] using hmem,
              congrArg Fin.val hsource⟩

/-- The finite path table produces a walk of at most one edge
per vertex for every connected endpoint. The numeric TM2 closure
therefore reaches all of them after the source-paid `n` rounds. -/
theorem numericUndirectedReachedAt_complete {n m : ℕ}
    (source target : Fin m → Fin n)
    (start finish : Fin n)
    (hconnected : Relation.EqvGen
      (EndpointStep source target) start finish) :
    finish.val ∈
      numericUndirectedReachedAt source target start n := by
  obtain ⟨walk, hwalk⟩ :=
    pathTableAt_complete source target
      (List.finRange m) (by intro row; simp)
      start finish hconnected
  have hwalk' : pathTableAt source target
      (List.finRange m) start n finish = some walk := by
    simpa using hwalk
  have hlength : walk.length ≤ n := by
    exact pathTableAt_length_le_rounds
      source target (List.finRange m) start n finish walk hwalk'
  exact numericUndirectedReachedAt_mem_of_walk
    source target walk n hlength

/-- Valid numeric endpoint rows have exactly the bounded connected
component as their machine output when the source vertex row has one
physical frame per vertex. -/
theorem numericUndirectedReachabilityProgram_connected {n m : ℕ}
    (source target : Fin m → Fin n)
    (vertices : List ℕ) (hvertices : vertices.length = n)
    (start finish : Fin n) :
    finish.val ∈ numericUndirectedReachabilityProgram.run
        ((numericUndirectedEdgeRows source target, vertices),
          start.val) ↔
      Relation.EqvGen (EndpointStep source target) start finish := by
  rw [numericUndirectedReachabilityProgram_run, hvertices]
  constructor
  · intro hmem
    obtain ⟨found, hval, hconnected⟩ :=
      numericUndirectedReachedAt_sound source target
        start n finish.val hmem
    have hsame : found = finish := Fin.val_injective hval
    simpa [hsame] using hconnected
  · exact numericUndirectedReachedAt_complete
      source target start finish

end SymPlGH.Bridge
