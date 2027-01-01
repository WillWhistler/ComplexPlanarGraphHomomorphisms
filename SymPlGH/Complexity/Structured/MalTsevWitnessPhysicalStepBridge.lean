module

public import SymPlGH.Complexity.Structured.MalTsevWitnessPhysicalQuery
public import SymPlGH.Core.MalTsevWitnessMembership

/-!
# Soundness of one physical witness step

Once the physical first-occurrence table is identified with a certified
semantic witness table, every accepted encoded update is the semantic
`membershipStep`. This theorem concerns one step; the outer
source-paid membership fold is a separate construction.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core
open SymPlGH.Encoding.Table

private theorem selected_ofFn_getD {d n : ℕ}
    (default : Fin d) (tuple : Fin n → Fin d)
    (index : Fin n) :
    (List.ofFn tuple)[index.val]?.getD default = tuple index := by
  simp

/-- If the checked physical update succeeds, the certified semantic
table accepts the same step and its next tuple is exactly the printed
row. The only table hypothesis identifies the certified query function
with the physically stored rows. -/
theorem malTsevWitnessSelectedStep_sound
    {d n : ℕ} {relation : (Fin n → Fin d) → Prop}
    (table : MalTsevWitnessTable relation)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (hquery : ∀ (i : Fin n) (value : Fin d),
      table.query i value =
        physicalMalTsevWitnessQuery n keys rows i.val value)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target current : Fin n → Fin d)
    (index : Fin n)
    (hvalid : ((malTsevWitnessSelectedStepProgram d default operation).run
      (n, (index.val,
        ((List.ofFn target, List.ofFn current), (keys, rows))))).1 = true) :
    ∃ next : Fin n → Fin d,
      table.membershipStep operation target current index =
        some next ∧
      ((malTsevWitnessSelectedStepProgram d default operation).run
        (n, (index.val,
          ((List.ofFn target, List.ofFn current), (keys, rows))))).2 =
        List.ofFn next := by
  let first := (malTsevWitnessQueryProgram d).run
    (n, ((index.val, current index), (keys, rows)))
  let second := (malTsevWitnessQueryProgram d).run
    (n, ((index.val, target index), (keys, rows)))
  have hdetails := (malTsevWitnessSelectedStepProgram_valid_iff
    d n index.val default operation
    (List.ofFn target) (List.ofFn current) keys rows).mp hvalid
  simp only [selected_ofFn_getD] at hdetails
  obtain ⟨_, _, hfirstValid, hsecondValid, hprefix, _, _⟩ := hdetails
  obtain ⟨firstWitness, hfirstQuery, hfirstRow⟩ :=
    malTsevWitnessQueryProgram_eq_ofFn_physical_of_valid
      d n index.val (current index) keys rows hfirstValid
  obtain ⟨secondWitness, hsecondQuery, hsecondRow⟩ :=
    malTsevWitnessQueryProgram_eq_ofFn_physical_of_valid
      d n index.val (target index) keys rows hsecondValid
  have hsemanticFirst : table.query index (current index) =
      some firstWitness := by
    rw [hquery]
    exact hfirstQuery
  have hsemanticSecond : table.query index (target index) =
      some secondWitness := by
    rw [hquery]
    exact hsecondQuery
  have hcommon : ∀ j : Fin n, j.val < index.val →
      firstWitness j = secondWitness j := by
    intro j hj
    have hrows : (List.ofFn firstWitness).take index.val =
        (List.ofFn secondWitness).take index.val := by
      rw [← hfirstRow, ← hsecondRow]
      exact hprefix
    have hentry := congrArg
      (fun row : List (Fin d) => row[j.val]?) hrows
    simpa [List.getElem?_take, hj] using hentry
  let next := tupleTernaryOperation operation
    current firstWitness secondWitness
  refine ⟨next, ?_, ?_⟩
  · simp only [MalTsevWitnessTable.membershipStep,
      hsemanticFirst, hsemanticSecond]
    rw [ite_eq_left hcommon]
  · rw [malTsevWitnessSelectedStepProgram_next]
    simp only [selected_ofFn_getD]
    rw [hfirstRow, hsecondRow]
    rw [malTsevPointwiseProgram_eq_ofFn d n default operation
      (List.ofFn current) (List.ofFn firstWitness)
      (List.ofFn secondWitness) (by simp) (by simp) (by simp)]
    simp [next, entry]; rfl

/-- A successful semantic step makes the checked physical update accept
and print that same next tuple. Together with the soundness theorem,
this gives one-step equivalence under the query-representation premise. -/
theorem malTsevWitnessSelectedStep_complete
    {d n : ℕ} {relation : (Fin n → Fin d) → Prop}
    (table : MalTsevWitnessTable relation)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (hquery : ∀ (i : Fin n) (value : Fin d),
      table.query i value =
        physicalMalTsevWitnessQuery n keys rows i.val value)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target current next : Fin n → Fin d)
    (index : Fin n)
    (hstep : table.membershipStep operation target current index =
      some next) :
    let result := (malTsevWitnessSelectedStepProgram d default operation).run
      (n, (index.val,
        ((List.ofFn target, List.ofFn current), (keys, rows))))
    result.1 = true ∧ result.2 = List.ofFn next := by
  have hdetails :
      (∀ j : Fin n, j < index →
        (match table.query index (current index) with
        | some first => first j
        | none => default) =
        (match table.query index (target index) with
        | some second => second j
        | none => default)) := by
    unfold MalTsevWitnessTable.membershipStep at hstep
    cases hfirst : table.query index (current index) with
    | none => simp [hfirst] at hstep
    | some first =>
      cases hsecond : table.query index (target index) with
      | none => simp [hfirst, hsecond] at hstep
      | some second =>
        have hprefix : ∀ j : Fin n, j < index →
            first j = second j := by
          simpa [hfirst, hsecond] using
            (show (∀ j : Fin n, j < index → first j = second j) ∧
              tupleTernaryOperation operation current first second = next from
              (by simpa [hfirst, hsecond] using hstep)).1
        simpa [hfirst, hsecond] using hprefix
  cases hfirst : table.query index (current index) with
  | none =>
      simp [MalTsevWitnessTable.membershipStep, hfirst] at hstep
  | some firstWitness =>
      cases hsecond : table.query index (target index) with
      | none =>
          simp [MalTsevWitnessTable.membershipStep,
            hfirst, hsecond] at hstep
      | some secondWitness =>
          have hfirstPhysical :
              physicalMalTsevWitnessQuery n keys rows index.val
                (current index) = some firstWitness := by
            rw [← hquery]
            exact hfirst
          have hsecondPhysical :
              physicalMalTsevWitnessQuery n keys rows index.val
                (target index) = some secondWitness := by
            rw [← hquery]
            exact hsecond
          obtain ⟨hfirstValid, hfirstRow⟩ :=
            malTsevWitnessQueryProgram_of_physical_some
              d n index.val (current index) keys rows
              firstWitness hfirstPhysical
          obtain ⟨hsecondValid, hsecondRow⟩ :=
            malTsevWitnessQueryProgram_of_physical_some
              d n index.val (target index) keys rows
              secondWitness hsecondPhysical
          have hprefix : ∀ j : Fin n, j < index →
              firstWitness j = secondWitness j := by
            simpa [hfirst, hsecond] using hdetails
          have htake :
              (List.ofFn firstWitness).take index.val =
                (List.ofFn secondWitness).take index.val := by
            apply List.ext_getElem
            · simp
            · intro j hleft hright
              have hj : j < index.val := by
                simpa using hleft
              have hjfin : j < n := by omega
              simpa [List.getElem_take] using
                hprefix ⟨j, hjfin⟩ (Fin.lt_def.mpr hj)
          have hvalid :
              ((malTsevWitnessSelectedStepProgram d default operation).run
                (n, (index.val,
                  ((List.ofFn target, List.ofFn current),
                    (keys, rows))))).1 = true := by
            apply (malTsevWitnessSelectedStepProgram_valid_iff
              d n index.val default operation
              (List.ofFn target) (List.ofFn current) keys rows).mpr
            simp only [selected_ofFn_getD]
            refine ⟨by simp, index.isLt,
              hfirstValid, hsecondValid, ?_, ?_, ?_⟩
            · rw [hfirstRow, hsecondRow]
              exact htake
            · rw [hfirstRow]
              simp
            · rw [hsecondRow]
              simp
          obtain ⟨other, hother, hrow⟩ :=
            malTsevWitnessSelectedStep_sound table keys rows hquery
              default operation target current index hvalid
          have heq : other = next :=
            Option.some.inj (hother.symm.trans hstep)
          exact ⟨hvalid, heq ▸ hrow⟩

/-- The Boolean validity bit and printed tuple as one optional update.
This is a semantic specification of the encoded step, not the
source-paid outer fold. -/
noncomputable def physicalMalTsevMembershipStep
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target : Fin n → Fin d)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (index : Fin n) (current : List (Fin d)) :
    Option (List (Fin d)) :=
  let result := (malTsevWitnessSelectedStepProgram d default operation).run
    (n, (index.val, ((List.ofFn target, current), (keys, rows))))
  if result.1 then some result.2 else none

/-- Under an exact table representation, the optional encoded update
is the list serialization of the semantic witness update. -/
theorem physicalMalTsevMembershipStep_eq_semantic
    {d n : ℕ} {relation : (Fin n → Fin d) → Prop}
    (table : MalTsevWitnessTable relation)
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d)))
    (hquery : ∀ (i : Fin n) (value : Fin d),
      table.query i value =
        physicalMalTsevWitnessQuery n keys rows i.val value)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target current : Fin n → Fin d)
    (index : Fin n) :
    physicalMalTsevMembershipStep default operation target
        keys rows index (List.ofFn current) =
      (table.membershipStep operation target current index).map
        List.ofFn := by
  cases hstep : table.membershipStep operation target current index with
  | none =>
      by_cases hvalid :
          ((malTsevWitnessSelectedStepProgram d default operation).run
            (n, (index.val,
              ((List.ofFn target, List.ofFn current),
                (keys, rows))))).1 = true
      · obtain ⟨next, hsemantic, _⟩ :=
          malTsevWitnessSelectedStep_sound table keys rows hquery
            default operation target current index hvalid
        rw [hstep] at hsemantic
        cases hsemantic
      · simp [physicalMalTsevMembershipStep, hvalid]
  | some next =>
      obtain ⟨hvalid, hrow⟩ :=
        malTsevWitnessSelectedStep_complete table keys rows hquery
          default operation target current next index hstep
      simp [physicalMalTsevMembershipStep, hvalid, hrow]

end SymPlGH.Complexity.Structured
