module

public import SymPlGH.Bridge.Numeric.NumericDirectedReachabilityProgram

/-!
# Correctness of the costed directed closure machine

The machine closes a numeric ordered-edge relation for a fixed number
of scans. Soundness holds for arbitrary lists. A directed chain of no
more than the supplied round count is always reached. The W4 train
palette supplies a uniform chain-length bound separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.TM2ThreadedListFold

/-- The relation encoded by an arbitrary numeric ordered-edge row. -/
def NumericDirectedStep (edges : List (ℕ × ℕ))
    (source target : ℕ) : Prop :=
  (source, target) ∈ edges

/-- Literal reached row after the stated number of complete scans. -/
noncomputable def numericDirectedReachedAt
    (edges : List (ℕ × ℕ)) (start rounds : ℕ) : List ℕ :=
  (stateAfter numericDirectedReachMarkerStep
    (edges, [start]) (List.replicate rounds ())).2

/-- After zero rounds only the start is reached. -/
@[simp] theorem numericDirectedReachedAt_zero
    (edges : List (ℕ × ℕ)) (start : ℕ) :
    numericDirectedReachedAt edges start 0 = [start] := rfl

/-- The vertices reached after `rounds + 1` rounds are one reach round applied to those reached
    after `rounds` rounds. -/
theorem numericDirectedReachedAt_succ
    (edges : List (ℕ × ℕ)) (start rounds : ℕ) :
    numericDirectedReachedAt edges start (rounds + 1) =
      numericDirectedReachRoundProgram.run
        (edges, numericDirectedReachedAt edges start rounds) := by
  let previous := stateAfter numericDirectedReachMarkerStep
    (edges, [start]) (List.replicate rounds ())
  have hedges : previous.1 = edges :=
    (numeric_directed_reach_prefix_invariant
      edges [start] (List.replicate rounds ())).1
  simp only [numericDirectedReachedAt,
    List.replicate_succ', stateAfter_append_singleton]
  change (numericDirectedReachMarkerStep
    (previous, ())).2 =
      numericDirectedReachRoundProgram.run (edges, previous.2)
  simp only [numericDirectedReachMarkerStep]
  have hp : previous = (edges, previous.2) :=
    Prod.ext hedges rfl
  rw [hp]

/-- Lift a numeric path back to a finite typed vertex set when every
literal edge has finite endpoints and the edge table presents the
typed relation exactly. -/
theorem numericDirectedReflTransGen_lift
    {count : ℕ} (edges : List (ℕ × ℕ))
    (R : Fin count → Fin count → Prop)
    (hvalid : ∀ edge ∈ edges,
      edge.1 < count ∧ edge.2 < count)
    (hrelation : ∀ source target : Fin count,
      NumericDirectedStep edges source.val target.val ↔
        R source target)
    (start : Fin count) {target : ℕ}
    (hpath : Relation.ReflTransGen
      (NumericDirectedStep edges) start.val target) :
    ∃ finish : Fin count,
      finish.val = target ∧
        Relation.ReflTransGen R start finish := by
  induction hpath with
  | refl =>
      exact ⟨start, rfl, Relation.ReflTransGen.refl⟩
  | @tail middle target hprefix hedge ih =>
      obtain ⟨source, hsource, hreach⟩ := ih
      have htarget : target < count :=
        (hvalid (middle, target) hedge).2
      let finish : Fin count := ⟨target, htarget⟩
      have hstep : R source finish :=
        (hrelation source finish).mp (by
          change (source.val, finish.val) ∈ edges
          change (middle, target) ∈ edges at hedge
          simpa only [hsource] using hedge)
      exact ⟨finish, rfl, hreach.tail hstep⟩

end SymPlGH.Bridge
