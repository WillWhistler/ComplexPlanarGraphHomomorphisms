module

public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerSourcePaidTransition
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerRawSelectedProvenance
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Bridge.Presented.PresentedQuadraticPrimePowerGuardedTrace

/-!
# Semantic witness for a paid selected prime-power pivot

The physical selector's unit branch changes the source carrier to an
orthogonal kernel. This dependent witness keeps that varying carrier
and its exact quadratic sum attached to the physical Schur state.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core SymPlGH.Statement
open SymPlGH.Complexity.TM2ThreadedListFold
open scoped Classical BigOperators

universe u

/-- A semantic witness for a prime-power quadratic sum: a finite abelian group with a phase
    function. -/
structure PrimePowerSourceWitness
    {d : ℕ} (P : Presentation d)
    (embedding : P.K →+* ℂ)
    (p a : ℕ) where
  Carrier : Type u
  group : AddCommGroup Carrier
  finite : Fintype Carrier
  phase : Carrier → ℂ
  width : ℕ
  state : letI : AddCommGroup Carrier := group
    PrimePowerSourceState P embedding p a width phase

attribute [instance] PrimePowerSourceWitness.group
  PrimePowerSourceWitness.finite

/-- The phase sum of a witness. -/
noncomputable def PrimePowerSourceWitness.sum
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p a : ℕ}
    (witness : PrimePowerSourceWitness.{u} P embedding p a) : ℂ := by
  letI : Fintype witness.Carrier := witness.finite
  exact ∑ x : witness.Carrier, witness.phase x

/-- The witness of a source state. -/
noncomputable def PrimePowerSourceWitness.ofState
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p a width : ℕ}
    {A : Type u} [AddCommGroup A] [Fintype A]
    {phase : A → ℂ}
    (state : PrimePowerSourceState P embedding
      p a width phase) :
    PrimePowerSourceWitness.{u} P embedding p a := {
  Carrier := A
  group := inferInstance
  finite := inferInstance
  phase := phase
  width := width
  state := state
}

/-- A unit raw selector pays exactly one physical cyclic or pair
block and returns a smaller source witness whose physical state is
the actual paid automatic Schur output. -/
theorem PrimePowerSourceState.exists_unit_selected_witness
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p a width : ℕ}
    {A : Type u} [AddCommGroup A] [Fintype A]
    {phase : A → ℂ}
    (state : PrimePowerSourceState P embedding p a width phase)
    (hp : p.Prime) (ha : 0 < a)
    (hwidth : 0 < width)
    (hunit : IsUnit
      (((primePowerRawGramSelectProgram p a).run
        state.rows).2.2.2 : ZMod (p ^ a))) :
    ∃ witness : PrimePowerSourceWitness.{u}
        P embedding p a,
      witness.width < width ∧
      witness.state.root = state.root ∧
      (witness.state.rows, witness.state.phases) =
        (P.quadraticAutomaticStepProgram
          p a hp ha state.root).run
            (state.rows, state.phases) ∧
      (∑ x : A, phase x) =
        embedding
          ((P.quadraticAutomaticBlockValueProgram
            p a hp ha state.root).run
              (state.rows, state.phases)) *
          witness.sum := by
  cases width with
  | zero => omega
  | succ n =>
    obtain ⟨rawFirst, hrawFirst,
      rawSecond, hrawSecond,
      hposition, hcross⟩ :=
        primePowerRawGramSelectProgram_unit_physical
          p a hp ha state.rows hunit
    rcases primePowerAutomaticPivotProgram_sound_of_unitEntry
        p a (n + 1) hp ha state.rows state.square
        rawFirst hrawFirst rawSecond hrawSecond
        hposition hcross with hcyclic | hpair
    · obtain ⟨pivotIndex, hpivot, htag,
        hselfRaw⟩ := hcyclic
      let pivot : Fin (n + 1) := ⟨pivotIndex, hpivot⟩
      have hself : IsUnit
          (primePowerGramRead state.rows pivot.val
            pivot.val : ZMod (p ^ a)) := by
        simpa only [pivot, primePowerGramRead] using
          hselfRaw
      obtain ⟨projection, nextState, hroot,
        hphysical, hhalf, hfactor⟩ :=
        state.exists_cyclic_paid_next hp ha pivot
          rawSecond htag hself
      let witness : PrimePowerSourceWitness.{u}
          P embedding p a := {
        Carrier := projection.ker
        group := inferInstance
        finite := inferInstance
        phase := fun x => phase x.val
        width := n
        state := nextState
      }
      refine ⟨witness, by simp [witness],
        hroot, ?_, ?_⟩
      · rw [P.quadraticAutomaticStepProgram_run,
          htag]
        exact hphysical
      · change (∑ x : A, phase x) =
          embedding
            ((P.quadraticAutomaticBlockValueProgram
              p a hp ha state.root).run
                (state.rows, state.phases)) *
            ∑ y : projection.ker, phase y.val
        exact hfactor
    · obtain ⟨htag, hfirstWidth,
        hsecondWidth, hdistinct,
        hdetRaw⟩ := hpair
      cases n with
      | zero =>
        have hfirstZero : rawFirst = 0 := by omega
        have hsecondZero : rawSecond = 0 := by omega
        exact False.elim (hdistinct (by omega))
      | succ remaining =>
        let first : Fin (remaining + 2) :=
          ⟨rawFirst, hfirstWidth⟩
        let second : Fin (remaining + 2) :=
          ⟨rawSecond, hsecondWidth⟩
        have hdistinctFin : first ≠ second := by
          intro heq
          exact hdistinct (congrArg Fin.val heq)
        have hdet : IsUnit
            ((primePowerGramRead state.rows
                first.val first.val : ZMod (p ^ a)) *
              primePowerGramRead state.rows
                second.val second.val -
              (primePowerGramRead state.rows
                first.val second.val : ZMod (p ^ a)) *
              primePowerGramRead state.rows
                first.val second.val) := by
          simpa only [first, second,
            primePowerGramRead] using hdetRaw
        obtain ⟨projection, nextState, hroot,
          hphysical, hhalf, hfactor⟩ :=
            state.exists_pair_paid_next hp ha
              first second hdistinctFin htag hdet
        let witness : PrimePowerSourceWitness.{u}
            P embedding p a := {
          Carrier := projection.ker
          group := inferInstance
          finite := inferInstance
          phase := fun x => phase x.val
          width := remaining
          state := nextState
        }
        refine ⟨witness, by simp [witness],
          hroot, ?_, ?_⟩
        · rw [P.quadraticAutomaticStepProgram_run,
            htag]
          exact hphysical
        · change (∑ x : A, phase x) =
            embedding
              ((P.quadraticAutomaticBlockValueProgram
                p a hp ha state.root).run
                  (state.rows, state.phases)) *
              ∑ y : projection.ker, phase y.val
          exact hfactor

/-- One guarded physical tick either holds a no-unit state or
appends the same paid block that exactly factors its current source
sum. The surviving carrier is stored in a dependent witness. -/
theorem PrimePowerSourceState.exists_guarded_tick_witness
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p a width : ℕ}
    {A : Type u} [AddCommGroup A] [Fintype A]
    {phase : A → ℂ}
    (state : PrimePowerSourceState P embedding p a width phase)
    (hp : p.Prime) (ha : 0 < a) :
    let output :=
      (P.quadraticGuardedBlockTraceTickProgram
        p a hp ha state.root).run
          (((state.rows, state.phases), []), ())
    ∃ witness : PrimePowerSourceWitness.{u}
        P embedding p a,
      witness.state.root = state.root ∧
      (witness.state.rows, witness.state.phases) = output.1 ∧
      (∑ x : A, phase x) =
        embedding output.2.prod * witness.sum := by
  by_cases hunit : IsUnit
      (((primePowerRawGramSelectProgram p a).run
        state.rows).2.2.2 : ZMod (p ^ a))
  · obtain ⟨rawFirst, hrawFirst, -, -, -, -⟩ :=
      primePowerRawGramSelectProgram_unit_physical
        p a hp ha state.rows hunit
    have hwidth : 0 < width := by
      have hrows := state.square.1
      omega
    obtain ⟨witness, hsmaller, hroot,
        hphysical, hfactor⟩ :=
      state.exists_unit_selected_witness
        hp ha hwidth hunit
    refine ⟨witness, hroot, ?_, ?_⟩
    · rw [P.quadraticGuardedBlockTraceTickProgram_unit
        p a hp ha state.root
        (state.rows, state.phases) [] () hunit]
      rw [P.quadraticAutomaticBlockTraceTickProgram_run]
      have hnonempty : state.rows.length ≠ 0 := by
        rw [state.square.1]
        omega
      simp only [hnonempty, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.nil_append]
      exact hphysical
    · rw [P.quadraticGuardedBlockTraceTickProgram_unit
        p a hp ha state.root
        (state.rows, state.phases) [] () hunit]
      rw [P.quadraticAutomaticBlockTraceTickProgram_run]
      have hnonempty : state.rows.length ≠ 0 := by
        rw [state.square.1]
        omega
      simp only [hnonempty, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.nil_append, List.prod_singleton]
      exact hfactor
  · let witness :=
      PrimePowerSourceWitness.ofState state
    refine ⟨witness, rfl, ?_, ?_⟩
    · rw [P.quadraticGuardedBlockTraceTickProgram_noUnit
        p a hp ha state.root
        (state.rows, state.phases) [] () hunit]
      rfl
    · rw [P.quadraticGuardedBlockTraceTickProgram_noUnit
        p a hp ha state.root
        (state.rows, state.phases) [] () hunit]
      simp [witness, PrimePowerSourceWitness.ofState,
        PrimePowerSourceWitness.sum]
      rfl

/-- The guarded tick reads the same physical state regardless of
earlier block values and appends its new value, if any, at the end. -/
theorem Presentation.quadraticGuardedBlockTraceTick_values_append
    {d : ℕ} (P : Presentation d)
    (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (root : P.K)
    (state : List (List ℕ) × List P.K)
    (values : List P.K) :
    let single :=
      (P.quadraticGuardedBlockTraceTickProgram
        p a hp ha root).run ((state, []), ())
    (P.quadraticGuardedBlockTraceTickProgram
      p a hp ha root).run
        ((state, values), ()) =
      (single.1, values ++ single.2) := by
  rw [P.quadraticGuardedBlockTraceTickProgram_run,
    P.quadraticGuardedBlockTraceTickProgram_run]
  split_ifs with hguard
  · simp
  · rcases state with ⟨gram, phases⟩
    rw [P.quadraticAutomaticBlockTraceTickProgram_run,
      P.quadraticAutomaticBlockTraceTickProgram_run]
    split_ifs <;> simp only [List.nil_append,
      List.append_nil]

/-- The source quadratic sum is invariant through every tick of the
actual paid guarded trace after multiplying by the ordered printed
block values. The surviving carrier may change at each pivot. -/
theorem PrimePowerSourceWitness.exists_guarded_fold_witness
    {d : ℕ} {P : Presentation d}
    {embedding : P.K →+* ℂ}
    {p a : ℕ}
    (witness : PrimePowerSourceWitness.{u}
      P embedding p a)
    (hp : p.Prime) (ha : 0 < a)
    (root : P.K) (hroot : witness.state.root = root)
    (values : List P.K) (ticks : List Unit) :
    let final := foldWords
      (P.quadraticGuardedBlockTraceTickProgram
        p a hp ha root).run
      (((witness.state.rows,
          witness.state.phases), values), ticks)
    ∃ finalWitness : PrimePowerSourceWitness.{u}
        P embedding p a,
      finalWitness.state.root = root ∧
      (finalWitness.state.rows,
        finalWitness.state.phases) = final.1 ∧
      (values.map embedding).prod * witness.sum =
        (final.2.map embedding).prod *
          finalWitness.sum := by
  induction ticks generalizing witness values with
  | nil =>
      exact ⟨witness, hroot, rfl, rfl⟩
  | cons tick rest ih =>
      cases tick
      let single :=
        (P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root).run
            (((witness.state.rows,
                witness.state.phases), []), ())
      let next :=
        (P.quadraticGuardedBlockTraceTickProgram
          p a hp ha root).run
            (((witness.state.rows,
                witness.state.phases), values), ())
      have hstep :=
        witness.state.exists_guarded_tick_witness hp ha
      rw [hroot] at hstep
      obtain ⟨nextWitness, hnextRoot,
          hnextPhysical, hnextSum⟩ := hstep
      have happend :=
        Presentation.quadraticGuardedBlockTraceTick_values_append P
          p a hp ha root
          (witness.state.rows,
            witness.state.phases) values
      have hnext : next =
          ((nextWitness.state.rows,
              nextWitness.state.phases),
            values ++ single.2) := by
        change
          (P.quadraticGuardedBlockTraceTickProgram
            p a hp ha root).run
              (((witness.state.rows,
                  witness.state.phases), values), ()) = _
        dsimp only at happend
        rw [happend, ← hnextPhysical]
      have hrootNext : nextWitness.state.root = root :=
        hnextRoot
      have hsum : witness.sum =
          embedding single.2.prod * nextWitness.sum := by
        change
          (∑ x : witness.Carrier, witness.phase x) =
            embedding single.2.prod * nextWitness.sum
        exact hnextSum
      obtain ⟨finalWitness, hfinalRoot,
          hfinalPhysical, hfinalSum⟩ :=
        ih nextWitness hrootNext
          (values ++ single.2)
      refine ⟨finalWitness, hfinalRoot, ?_, ?_⟩
      · change
          (finalWitness.state.rows,
            finalWitness.state.phases) =
            (foldWords
              (P.quadraticGuardedBlockTraceTickProgram
                p a hp ha root).run
              (next, rest)).1
        rw [hnext]
        exact hfinalPhysical
      · change
          (values.map embedding).prod * witness.sum =
            ((foldWords
              (P.quadraticGuardedBlockTraceTickProgram
                p a hp ha root).run
              (next, rest)).2.map embedding).prod *
                finalWitness.sum
        calc
          (values.map embedding).prod * witness.sum =
              (values.map embedding).prod *
                (embedding single.2.prod *
                  nextWitness.sum) := by rw [hsum]
          _ = ((values ++ single.2).map embedding).prod *
                nextWitness.sum := by
            simp only [List.map_append, List.prod_append,
              map_list_prod]
            ring
          _ = ((foldWords
                (P.quadraticGuardedBlockTraceTickProgram
                  p a hp ha root).run
                (next, rest)).2.map embedding).prod *
                  finalWitness.sum := by
            rw [hnext]
            exact hfinalSum

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
