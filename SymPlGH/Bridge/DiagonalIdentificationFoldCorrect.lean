module

public import SymPlGH.Bridge.DiagonalIdentificationCappedFoldProgram

/-!
# Typed meaning of a full numeric identification transcript

The transcript consists of one inverse-route table per actual
identification, followed by the remaining bijective occurrence row.
It is compared with the typed finite schedule, including the final
relabeling. The output is still an abstract route transcript; physical
inverse-crossing and inverse-curl resources are supplied separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

/-- Numeric route tables for width-decreasing steps only. The final
bijection is recorded by `terminalRow`. -/
def DiagonalIdentificationSchedule.stepRouteRows
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    List (List ℕ) :=
  match schedule with
  | .done _ => []
  | .relabel _ _ => []
  | .step permutation tail =>
      List.ofFn (fun port => (permutation port).val) ::
        tail.stepRouteRows

/-- The final table of a same-width bijective relabeling. -/
def DiagonalIdentificationSchedule.terminalRow
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    List ℕ :=
  match schedule with
  | .done width => List.range width
  | .relabel _ permutation =>
      List.ofFn (fun port => (permutation port).val)
  | .step _ tail => tail.terminalRow

/-- Every proper surjection has a typed schedule whose complete
numeric transcript is exactly the result of the finite framed-marker
fold. The equality holds with any preexisting list of route tables,
which makes the inductive accumulation explicit. -/
theorem exists_numericIdentificationFoldSchedule
    (source target : ℕ)
    (index : Fin source → Fin target)
    (hsurj : Function.Surjective index) :
    ∃ schedule : DiagonalIdentificationSchedule source target,
      (∀ table : (Fin source → Domain d) → F,
        schedule.applyTable table =
          fun assignment => table (assignment ∘ index)) ∧
      (∀ history : List (List ℕ),
        stateAfter numericIdentificationFoldStepProgram.run
          ((target,
            List.ofFn (fun port : Fin source => (index port).val)),
            history)
          (List.replicate (source - target) ()) =
        ((target, schedule.terminalRow),
          history ++ schedule.stepRouteRows)) := by
  have hle : target ≤ source := by
    simpa using Fintype.card_le_of_surjective index hsurj
  by_cases heq : source = target
  · subst target
    cases source with
    | zero =>
        refine ⟨.done 0, ?_, ?_⟩
        · intro table
          funext assignment
          change table assignment = table (assignment ∘ index)
          congr 1
          funext port
          exact port.elim0
        · intro history
          simp [stateAfter,
            DiagonalIdentificationSchedule.terminalRow,
            DiagonalIdentificationSchedule.stepRouteRows]
    | succ n =>
        have hinj : Function.Injective index :=
          (Finite.injective_iff_surjective).mpr hsurj
        let permutation := Equiv.ofBijective index ⟨hinj, hsurj⟩
        refine ⟨.relabel n permutation, ?_, ?_⟩
        · intro table
          rfl
        · intro history
          simp only [stateAfter, Nat.sub_self,
            List.replicate_zero, List.foldl_nil,
            DiagonalIdentificationSchedule.terminalRow,
            DiagonalIdentificationSchedule.stepRouteRows,
            List.append_nil]
          congr 1
  · have hlt : target < source :=
      Nat.lt_of_le_of_ne hle (Ne.symm heq)
    have htarget : 0 < target := by
      by_contra hzero
      have htargetZero : target = 0 := by omega
      subst target
      have hsource : 0 < source := by omega
      exact (index ⟨0, hsource⟩).elim0
    cases source with
    | zero => omega
    | succ source =>
        cases source with
        | zero => omega
        | succ left =>
            obtain ⟨first, second, hne, hequal, hfirstStep⟩ :=
              numericIdentificationFirstStepProgram_surjective
                (left := left) index hlt
            let route := deterministicReductionRoute left first second
            let reduced := deterministicReducedIndex left target index
              first second
            have hreduced : Function.Surjective reduced :=
              deterministicReducedIndex_surjective left target index
                hsurj first second hne hequal
            obtain ⟨tail, htail⟩ :=
              exists_numericIdentificationFoldSchedule
                (left + 1) target reduced hreduced
            refine ⟨.step route tail, ?_, ?_⟩
            · intro table
              change tail.applyTable
                  (fun assignment =>
                    table ((Fin.snoc assignment
                      (assignment (Fin.last left))) ∘ route)) = _
              rw [htail.1]
              funext assignment
              congr 1
              funext port
              have hfactor := deterministicReducedIndex_factor
                left target index first second hne hequal
              have h := congrFun hfactor port
              simpa [route, reduced, Function.comp_def,
                snoc_duplicateLastIndex] using
                (congrArg assignment h).symm
            · intro history
              have hcount : left + 2 - target =
                  (left + 1 - target) + 1 := by omega
              rw [hcount, List.replicate_succ]
              change stateAfter numericIdentificationFoldStepProgram.run
                (numericIdentificationFoldStepProgram.run
                  (((target,
                    List.ofFn (fun port : Fin (left + 2) =>
                      (index port).val)), history), ()))
                (List.replicate (left + 1 - target) ()) = _
              rw [numericIdentificationFoldStepProgram_run]
              have hactive : target <
                  (List.ofFn (fun port : Fin (left + 2) =>
                    (index port).val)).length := by
                simpa only [List.length_ofFn] using hlt
              simp only [numericIdentificationFoldStep, ite_eq_left hactive]
              rw [← numericIdentificationFirstStepProgram_run,
                hfirstStep]
              have htailHistory := htail.2
                (history ++ [List.ofFn
                  (fun port : Fin (left + 2) => (route port).val)])
              simpa only [DiagonalIdentificationSchedule.terminalRow,
                DiagonalIdentificationSchedule.stepRouteRows,
                List.append_assoc, List.singleton_append,
                reduced, route] using htailHistory
termination_by source

end SymPlGH.Bridge
