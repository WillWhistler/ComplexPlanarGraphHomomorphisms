module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotTraceSize
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotTraceSolutionPivot

/-!
# Solution transport through a reverse-ordered operation transcript

The generic fold theorem composes local solution equivalences when
each new control list is prepended to the accumulated inverse list.
The dense Smith specialization uses the printed pivot controls and
the independent matrix solution predicate.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.TM2ThreadedListFold

/-- Extend a state fold with reverse-ordered inverse controls. -/
def reverseTraceStep {State Entry Operation : Type}
    (step : State × Entry → State)
    (controls : State × Entry → List Operation)
    (packet : (State × List Operation) × Entry) :
    State × List Operation :=
  (step (packet.1.1, packet.2),
    controls (packet.1.1, packet.2) ++ packet.1.2)

/-- The first component of the reverse trace fold is the forward fold. -/
theorem reverseTraceStep_projection
    {State Entry Operation : Type}
    (step : State × Entry → State)
    (controls : State × Entry → List Operation)
    (initial : State) (old : List Operation)
    (schedule : List Entry) :
    (stateAfter (reverseTraceStep step controls)
      (initial, old) schedule).1 =
      stateAfter step initial schedule := by
  induction schedule generalizing initial old with
  | nil => rfl
  | cons entry remaining ih =>
      change (stateAfter (reverseTraceStep step controls)
        (reverseTraceStep step controls
          ((initial, old), entry)) remaining).1 =
        stateAfter step (step (initial, entry)) remaining
      exact ih _ _

/-- Local, canonical solution equivalences compose along any
finite schedule with inverse controls in reverse operation order. -/
theorem reverseTraceFold_solution_iff
    {State Entry Operation Label : Type}
    (step : State × Entry → State)
    (controls : State × Entry → List Operation)
    (labelStep : Label × Operation → Label)
    (solution : State → Label → Prop)
    (canonical : Label → Prop)
    (initial : State) (schedule : List Entry)
    (hstep : ∀ (consumed : List Entry) (entry : Entry)
      (remaining : List Entry),
      schedule = consumed ++ entry :: remaining →
      ∀ labels, canonical labels →
        (solution (step (stateAfter step initial consumed,
            entry)) labels ↔
          solution (stateAfter step initial consumed)
            (stateAfter labelStep labels
              (controls
                (stateAfter step initial consumed, entry)))))
    (hcanonical : ∀ (consumed : List Entry) (entry : Entry)
      (remaining : List Entry),
      schedule = consumed ++ entry :: remaining →
      ∀ labels, canonical labels →
        canonical (stateAfter labelStep labels
          (controls
            (stateAfter step initial consumed, entry))))
    (labels : Label) (hlabels : canonical labels) :
    solution (stateAfter step initial schedule) labels ↔
      solution initial
        (stateAfter labelStep labels
          (stateAfter (reverseTraceStep step controls)
            (initial, []) schedule).2) := by
  induction schedule using List.reverseRecOn generalizing labels with
  | nil => simp [stateAfter]
  | @append_singleton previous entry ih =>
      have hstepPrevious : ∀ (consumed : List Entry)
          (item : Entry) (remaining : List Entry),
          previous = consumed ++ item :: remaining →
          ∀ word, canonical word →
            (solution (step (stateAfter step initial consumed,
              item)) word ↔
              solution (stateAfter step initial consumed)
                (stateAfter labelStep word
                  (controls
                    (stateAfter step initial consumed, item)))) := by
        intro consumed item remaining hsplit
        apply hstep consumed item (remaining ++ [entry])
        simp [hsplit, List.append_assoc]
      have hcanonicalPrevious : ∀ (consumed : List Entry)
          (item : Entry) (remaining : List Entry),
          previous = consumed ++ item :: remaining →
          ∀ word, canonical word →
            canonical (stateAfter labelStep word
              (controls
                (stateAfter step initial consumed, item))) := by
        intro consumed item remaining hsplit
        apply hcanonical consumed item (remaining ++ [entry])
        simp [hsplit, List.append_assoc]
      let current := stateAfter step initial previous
      let earlier := (stateAfter
        (reverseTraceStep step controls)
          (initial, []) previous).2
      have hprojection := reverseTraceStep_projection step
        controls initial [] previous
      have htrace :
          (stateAfter (reverseTraceStep step controls)
            (initial, []) (previous ++ [entry])).2 =
          controls (current, entry) ++ earlier := by
        rw [stateAfter_append_singleton]
        change controls
          ((stateAfter (reverseTraceStep step controls)
            (initial, []) previous).1, entry) ++ earlier = _
        rw [hprojection]
      have hnewCanonical := hcanonical previous entry []
        (by simp) labels hlabels
      have hnewStep :
          solution (step (current, entry)) labels ↔
            solution current
              (stateAfter labelStep labels
                (controls (current, entry))) := by
        exact hstep previous entry [] (by simp) labels hlabels
      rw [stateAfter_append_singleton, htrace,
        stateAfter_append]
      exact hnewStep.trans
        (ih hstepPrevious hcanonicalPrevious _ hnewCanonical)

/-- Canonical matrix and coset invariants at every prefix of the
generated rectangular Smith schedule. -/
theorem densePivotFold_schedule_prefix_valid
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (consumed remaining : List ℕ)
    (hsplit : densePivotScheduleProgram.run system =
      consumed ++ remaining) :
    let current := stateAfter
      (densePivotFoldClientProgram p exponent).run
      (0, (system, coset)) consumed
    DenseSystemValid (p ^ exponent) current.2.1 ∧
      CosetValid (p ^ exponent) current.2.2 ∧
      current.2.1.1 = system.1 ∧
      current.2.2.1 = current.2.1.1 := by
  have hrange : List.range (min system.1 system.2.length) =
      consumed ++ remaining := by
    simpa only [densePivotScheduleProgram_run] using hsplit
  have hlength : consumed.length ≤
      min system.1 system.2.length := by
    have h := congrArg List.length hrange
    simp only [List.length_range, List.length_append] at h
    omega
  have hconsumed : consumed = List.range consumed.length := by
    have htake := congrArg
      (fun entries : List ℕ => entries.take consumed.length) hrange
    simpa [List.take_range, hlength] using htake.symm
  have hinvariants := densePivotFoldState_invariants p exponent
    consumed.length system coset hp hexponent hvalid hcoset
      hwidth hlength
  dsimp only at hinvariants
  rw [hconsumed]
  exact ⟨hinvariants.2.1, hinvariants.2.2.1,
    hinvariants.2.2.2.1,
    hinvariants.2.2.2.2.2.1⟩

/-- The controls used by the generic reverse-trace fold are the
exact controls printed by the source-paid Smith trace client. -/
theorem densePivotTraceClient_eq_reverseTraceStep
    (p exponent : ℕ) :
    (densePivotTraceClientProgram p exponent).run =
      reverseTraceStep
        (densePivotFoldClientProgram p exponent).run
        (fun packet :
          (ℕ × (DenseSystemWord × CosetWord)) × ℕ =>
          (densePivotStepReplayProgram p exponent).run
            (packet.1.1, packet.1.2.1)) := by
  funext packet
  rcases packet with ⟨⟨⟨start, system, coset⟩,
    transcript⟩, entry⟩
  simp [reverseTraceStep,
    densePivotTraceClientProgram_run]

/-- The paid rectangular Smith fold transports every canonical
diagonal-coordinate label to the original matrix by its physically
printed reverse transcript. The result does not assume that the
paired seed coset represents either solution set. -/
theorem densePivotTraceFoldProgram_solution_iff
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (labels : List ℕ)
    (hlength : labels.length = system.1)
    (hbound : ∀ label ∈ labels, label < p ^ exponent) :
    DenseSystemSolution (p ^ exponent)
      ((densePivotTraceFoldProgram p exponent).run
        (system, coset)).1.2.1 labels ↔
      DenseSystemSolution (p ^ exponent) system
        (stateAfter
          (fun pair : List ℕ × DensePivotReplayEntry =>
            inverseColumnReplayLabelStep (p ^ exponent)
              pair.1 pair.2)
          labels ((densePivotTraceFoldProgram p exponent).run
            (system, coset)).2) := by
  let step :
      (ℕ × (DenseSystemWord × CosetWord)) × ℕ →
        ℕ × (DenseSystemWord × CosetWord) :=
    (densePivotFoldClientProgram p exponent).run
  let controls :
      (ℕ × (DenseSystemWord × CosetWord)) × ℕ →
        List DensePivotReplayEntry :=
    fun packet => (densePivotStepReplayProgram p exponent).run
      (packet.1.1, packet.1.2.1)
  let labelStep : List ℕ × DensePivotReplayEntry → List ℕ :=
    fun pair => inverseColumnReplayLabelStep (p ^ exponent)
      pair.1 pair.2
  let solution :
      (ℕ × (DenseSystemWord × CosetWord)) → List ℕ → Prop :=
    fun state word =>
      DenseSystemSolution (p ^ exponent) state.2.1 word
  let canonical : List ℕ → Prop :=
    fun word => word.length = system.1 ∧
      ∀ value ∈ word, value < p ^ exponent
  let schedule := densePivotScheduleProgram.run system
  let initial : ℕ × (DenseSystemWord × CosetWord) :=
    (0, (system, coset))
  have hlocal : ∀ (consumed : List ℕ) (entry : ℕ)
      (remaining : List ℕ),
      schedule = consumed ++ entry :: remaining →
      ∀ word, canonical word →
        (solution (step (stateAfter step initial consumed,
            entry)) word ↔
          solution (stateAfter step initial consumed)
            (stateAfter labelStep word
              (controls
                (stateAfter step initial consumed, entry)))) := by
    intro consumed entry remaining hsplit word hword
    let current := stateAfter step initial consumed
    have hcurrent := densePivotFold_schedule_prefix_valid
      p exponent system coset hp hexponent hvalid hcoset
        hwidth consumed (entry :: remaining) hsplit
    dsimp only [step, initial] at hcurrent
    have hwordLength : word.length = current.2.1.1 :=
      hword.1.trans hcurrent.2.2.1.symm
    have hone := densePivotStepProgram_replay_solution_iff
      p exponent current.1 current.2.1 current.2.2
        hcurrent.1 hcurrent.2.1 hcurrent.2.2.2
        word hwordLength hword.2
    dsimp only [current] at hone
    rcases hstate : stateAfter step initial consumed with
      ⟨start, ⟨currentSystem, currentCoset⟩⟩
    simp only [solution, step, controls,
      densePivotFoldClientProgram_run] at ⊢
    simpa only [hstate] using hone
  have hlocalCanonical : ∀ (consumed : List ℕ)
      (entry : ℕ) (remaining : List ℕ),
      schedule = consumed ++ entry :: remaining →
      ∀ word, canonical word →
        canonical (stateAfter labelStep word
          (controls
            (stateAfter step initial consumed, entry))) := by
    intro consumed entry remaining hsplit word hword
    let current := stateAfter step initial consumed
    have hcurrent := densePivotFold_schedule_prefix_valid
      p exponent system coset hp hexponent hvalid hcoset
        hwidth consumed (entry :: remaining) hsplit
    dsimp only [step, initial] at hcurrent
    have hwordLength : word.length = current.2.2.1 :=
      (hword.1.trans hcurrent.2.2.1.symm).trans
        hcurrent.2.2.2.symm
    have hentries : ∀ control ∈
        (densePivotStepReplayProgram p exponent).run
          (current.1, current.2.1),
        InverseColumnReplayEntryValid current.2.2.1
          control := by
      intro control hmem
      rw [hcurrent.2.2.2]
      exact densePivotStepReplayProgram_entries_valid
        p exponent current.1 current.2.1 hcurrent.1
          control hmem
    have hlabels := inverseColumnReplayLabels_valid
      (p ^ exponent) current.2.2 hcurrent.2.1
        word hwordLength hword.2
        ((densePivotStepReplayProgram p exponent).run
          (current.1, current.2.1)) hentries
    change (stateAfter labelStep word
      ((densePivotStepReplayProgram p exponent).run
        (current.1, current.2.1))).length = system.1 ∧
      ∀ value ∈ stateAfter labelStep word
        ((densePivotStepReplayProgram p exponent).run
          (current.1, current.2.1)),
        value < p ^ exponent
    exact ⟨hlabels.1.trans
      (hcurrent.2.2.2.trans hcurrent.2.2.1),
      hlabels.2⟩
  have hgeneric := reverseTraceFold_solution_iff
    step controls labelStep solution canonical initial schedule
      hlocal hlocalCanonical labels ⟨hlength, hbound⟩
  have htrace :
      stateAfter (reverseTraceStep step controls)
        (initial, []) schedule =
      (densePivotTraceFoldProgram p exponent).run
        (system, coset) := by
    rw [densePivotTraceFoldProgram_run p exponent system
      coset hp hexponent hvalid hcoset hwidth]
    rw [← densePivotScheduleProgram_run system]
    exact congrArg
      (fun operation => stateAfter operation (initial, []) schedule)
      (densePivotTraceClient_eq_reverseTraceStep p exponent).symm
  have hstate : stateAfter step initial schedule =
      ((densePivotTraceFoldProgram p exponent).run
        (system, coset)).1 := by
    rw [← htrace]
    exact (reverseTraceStep_projection step controls initial
      [] schedule).symm
  rw [hstate, htrace] at hgeneric
  exact hgeneric

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
