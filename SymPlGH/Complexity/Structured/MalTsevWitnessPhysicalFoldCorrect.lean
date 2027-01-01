module

public import SymPlGH.Complexity.Structured.MalTsevWitnessPhysicalFoldClient
public import SymPlGH.Complexity.Structured.MalTsevWitnessPhysicalPrefix

/-!
# Correctness of the source-paid physical witness scan

The folded Boolean and row represent an optional current tuple. A
successful physical index step is the checked membership
step; failure remains absorbing. The generated target-frame list then
implements the semantic prefix recursion.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

private abbrev FoldState (d : ℕ) :=
  (ℕ × (List (Fin d) ×
    (List (ℕ × Fin d) × List (List (Fin d))))) ×
      (Bool × List (Fin d))

private def decodedFoldState {d : ℕ}
    (state : FoldState d) : Option (List (Fin d)) :=
  if state.2.1 then some state.2.2 else none

/-- One costed fold step has exactly the optional checked-step
semantics on a typed target, with failure absorbing. -/
private theorem decodedFoldState_client
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : Fin n → Fin d)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (flag : Bool) (current : List (Fin d))
    (index : Fin n) (value : Fin d) :
    decodedFoldState
      ((malTsevWitnessPhysicalFoldClient d default operation).run
        (((n, (List.ofFn target, (keys, rows))),
            (flag, current)), (index.val, value))) =
      (decodedFoldState
        ((n, (List.ofFn target, (keys, rows))),
          (flag, current))).bind
        (physicalMalTsevMembershipStep default operation target
          keys rows index) := by
  let step := (malTsevWitnessSelectedStepProgram d default operation).run
    (n, (index.val, ((List.ofFn target, current), (keys, rows))))
  rw [malTsevWitnessPhysicalFoldClient_run]
  change (if flag && step.1 then some step.2 else none) =
    (if flag then some current else none).bind
      (physicalMalTsevMembershipStep default operation target
        keys rows index)
  cases flag <;> cases hstep : step.1 <;>
    simp [physicalMalTsevMembershipStep, step, hstep]

/-- Every physically indexed prefix represents exactly the semantic
optional prefix. This proof uses the actual target frames, including
the final empty prefix at arity zero. -/
private theorem decodedFoldState_prefix
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : Fin n → Fin d)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (initial : List (Fin d))
    (k : ℕ) (hk : k ≤ n) :
    let entries := (List.ofFn target).mapIdx
      fun index value => (index, value)
    decodedFoldState
      (stateAfter
        (malTsevWitnessPhysicalFoldClient d default operation).run
        ((n, (List.ofFn target, (keys, rows))), (true, initial))
        (entries.take k)) =
      physicalMalTsevMembershipPrefix default operation target
        keys rows (some initial) k := by
  let entries := (List.ofFn target).mapIdx
    fun index value => (index, value)
  let base : FoldState d :=
    ((n, (List.ofFn target, (keys, rows))), (true, initial))
  let client := (malTsevWitnessPhysicalFoldClient
    d default operation).run
  change decodedFoldState
      (stateAfter client base (entries.take k)) =
    physicalMalTsevMembershipPrefix default operation target
      keys rows (some initial) k
  induction k with
  | zero =>
      simp [entries, base, decodedFoldState,
        physicalMalTsevMembershipPrefix]
  | succ k ih =>
      have hk0 : k < n := by omega
      have hentryBound : k < entries.length := by
        simp [entries]
        omega
      have hentry : entries[k] =
          (k, target ⟨k, hk0⟩) := by
        simp [entries, List.getElem_mapIdx]
      let old := stateAfter client base (entries.take k)
      have hcontext : old.1 = base.1 :=
        (malTsevWitnessPhysicalFoldClient_stateAfter
          d default operation base (entries.take k)).1
      calc
        decodedFoldState
          (stateAfter client base (entries.take (k + 1))) =
            decodedFoldState
              (client (old, entries[k])) := by
                rw [List.take_succ_eq_append_getElem hentryBound,
                  stateAfter_append_singleton]
        _ = (decodedFoldState old).bind
              (physicalMalTsevMembershipStep default operation target
                keys rows ⟨k, hk0⟩) := by
                rw [hentry]
                rcases old with ⟨context, ⟨flag, current⟩⟩
                change context =
                  (n, (List.ofFn target, (keys, rows))) at hcontext
                subst context
                exact decodedFoldState_client default operation
                  target keys rows flag current ⟨k, hk0⟩
                    (target ⟨k, hk0⟩)
        _ = physicalMalTsevMembershipPrefix default operation target
              keys rows (some initial) (k + 1) := by
                rw [ih (by omega)]
                simp [physicalMalTsevMembershipPrefix, hk0]

private theorem physicalFold_false_prefix
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (initial : FoldState d)
    (entries : List (ℕ × Fin d))
    (hfalse : initial.2.1 = false) :
    (stateAfter
      (malTsevWitnessPhysicalFoldClient d default operation).run
      initial entries).2.1 = false := by
  induction entries generalizing initial with
  | nil => simpa [stateAfter] using hfalse
  | cons entry entries ih =>
      have hnext :
          ((malTsevWitnessPhysicalFoldClient d default operation).run
            (initial, entry)).2.1 = false := by
        rcases initial with ⟨⟨n, ⟨target, ⟨keys, rows⟩⟩⟩,
          ⟨flag, current⟩⟩
        rcases entry with ⟨index, value⟩
        change flag = false at hfalse
        simp [malTsevWitnessPhysicalFoldClient_run, hfalse]
      exact ih _ hnext

private theorem physicalMalTsevMembershipPrefix_none
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : Fin n → Fin d)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d))) (k : ℕ) :
    physicalMalTsevMembershipPrefix default operation target
      keys rows none k = none := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [physicalMalTsevMembershipPrefix, ih]

/-- The source-paid scan's final bit is the exact physically
interpreted membership result, for either an absent or present base
row. All indices come from the typed target's physical frames. -/
theorem malTsevWitnessPhysicalScanProgram_typed
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : Fin n → Fin d)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (base : Option (List (Fin d))) :
    (malTsevWitnessPhysicalScanProgram d default operation).run
      ((n, (List.ofFn target, (keys, rows))),
        (base.isSome, base.getD [])) =
      (physicalMalTsevMembershipPrefix default operation target
        keys rows base n).isSome := by
  cases base with
  | none =>
      rw [malTsevWitnessPhysicalScanProgram_run]
      simp only [List.length_ofFn, decide_true, Bool.true_and]
      have hfalse := physicalFold_false_prefix default operation
        ((n, (List.ofFn target, (keys, rows))), (false, []))
        ((List.ofFn target).mapIdx fun index value => (index, value))
        rfl
      simpa [physicalMalTsevMembershipPrefix_none] using hfalse
  | some initial =>
      rw [malTsevWitnessPhysicalScanProgram_run]
      simp only [List.length_ofFn, decide_true, Bool.true_and]
      have hprefix := decodedFoldState_prefix default operation
        target keys rows initial n (le_refl n)
      have htake :
          (((List.ofFn target).mapIdx
            fun index value => (index, value)).take n) =
          (List.ofFn target).mapIdx
            fun index value => (index, value) := by simp
      dsimp only at hprefix
      rw [htake] at hprefix
      have hdecision := congrArg Option.isSome hprefix
      let final := stateAfter
        (malTsevWitnessPhysicalFoldClient d default operation).run
        ((n, (List.ofFn target, (keys, rows))), (true, initial))
        ((List.ofFn target).mapIdx
          fun index value => (index, value))
      change final.2.1 = _
      change (decodedFoldState final).isSome = _ at hdecision
      cases hflag : final.2.1 <;>
        simp [decodedFoldState, hflag] at hdecision ⊢ <;>
        exact hdecision

/-- Under an exact physical representation of the certified table's
queries and base, the standard-TM2 scan computes its semantic
membership decision. The table encoder itself is a separate resource. -/
theorem malTsevWitnessPhysicalScanProgram_certified
    {d n : ℕ} {relation : (Fin n → Fin d) → Prop}
    (table : SymPlGH.Core.MalTsevWitnessTable relation)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (hquery : ∀ (i : Fin n) (value : Fin d),
      table.query i value =
        physicalMalTsevWitnessQuery n keys rows i.val value)
    (base : Option (List (Fin d)))
    (hbase : base = table.base.map List.ofFn)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : Fin n → Fin d) :
    (malTsevWitnessPhysicalScanProgram d default operation).run
      ((n, (List.ofFn target, (keys, rows))),
        (base.isSome, base.getD [])) =
      table.decideMembership operation target := by
  rw [malTsevWitnessPhysicalScanProgram_typed]
  exact physicalMalTsevMembershipPrefix_isSome table keys rows
    hquery default operation target base hbase

/-- With the mathematical Mal'tsev preservation hypotheses, the same
source-paid physical scan accepts exactly the relation's members.
The physical witness-table representation remains an explicit input. -/
theorem malTsevWitnessPhysicalScanProgram_eq_true_iff_core
    {d n : ℕ} {relation : (Fin n → Fin d) → Prop}
    (table : SymPlGH.Core.MalTsevWitnessTable relation)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (hquery : ∀ (i : Fin n) (value : Fin d),
      table.query i value =
        physicalMalTsevWitnessQuery n keys rows i.val value)
    (base : Option (List (Fin d)))
    (hbase : base = table.base.map List.ofFn)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (hpreserves : SymPlGH.PreservesRelation operation relation)
    (target : Fin n → Fin d) :
    (malTsevWitnessPhysicalScanProgram d default operation).run
      ((n, (List.ofFn target, (keys, rows))),
        (base.isSome, base.getD [])) = true ↔
      relation target := by
  rw [malTsevWitnessPhysicalScanProgram_certified table keys rows
    hquery base hbase default operation target]
  exact table.decideMembership_eq_true_iff operation
    hmalTsev hpreserves target

end SymPlGH.Complexity.Structured
