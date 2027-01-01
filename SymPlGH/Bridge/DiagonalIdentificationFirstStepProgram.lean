module

public import SymPlGH.Bridge.DiagonalIdentificationRouteCorrect

/-!
# First compiled repeated-coordinate identification

This joins the physical collision search to the physical two-swap
route printer. Its total malformed-input behavior uses the pair of
zero positions if the search finds no duplicate. On a surjective
scope map with more occurrences than distinct variables, the
certified branch below shows that default is never used.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev DiagonalIdentificationFirstStepProgram.N := natBitEncoding
open DiagonalIdentificationFirstStepProgram
abbrev DiagonalIdentificationFirstStepProgram.L := listBitEncoding N
abbrev DiagonalIdentificationFirstStepProgram.Entry := prodBitEncoding N N
abbrev DiagonalIdentificationFirstStepProgram.Candidate := prodBitEncoding Entry Entry
private abbrev NN := prodBitEncoding N N

/-- Numeric first-step packet: inverse route table and reduced row. -/
noncomputable def numericIdentificationFirstStep (row : List ℕ) :
    List ℕ × List ℕ :=
  let pair := (numericFirstCollisionProgram.run row).getD
    ((0, 0), (0, 0))
  numericIdentificationRouteStep row pair.1.1 pair.2.1

/-- Standard-TM2 first-step program with row-major collision choice. -/
noncomputable def numericIdentificationFirstStepProgram :
    Program (List ℕ) (List ℕ × List ℕ)
      L (prodBitEncoding L L) := by
  let candidate : Program _ ((ℕ × ℕ) × (ℕ × ℕ))
      L Candidate :=
    (optionGetD Candidate ((0, 0), (0, 0))).comp
      numericFirstCollisionProgram
  let firstEntry := (projectFirst Entry Entry).comp candidate
  let secondEntry := (projectSecond Entry Entry).comp candidate
  let firstPosition := (projectFirst N N).comp firstEntry
  let secondPosition := (projectFirst N N).comp secondEntry
  exact (numericIdentificationRouteStepProgram.comp
    ((Program.identity L).fanout
      (firstPosition.fanout secondPosition))).transport
        numericIdentificationFirstStep
        (by
          intro row
          simp [numericIdentificationFirstStep,
            numericIdentificationRouteStepProgram_run,
            firstPosition, secondPosition,
            firstEntry, secondEntry, candidate])

/-- The first identification step program computes the first step. -/
@[simp] theorem numericIdentificationFirstStepProgram_run
    (row : List ℕ) :
    numericIdentificationFirstStepProgram.run row =
      numericIdentificationFirstStep row := rfl

/-- A proper surjection supplies a collision in the public numeric
table. The certified first branch therefore never takes its default. -/
theorem numericFirstCollisionProgram_surjective
    {source target : ℕ}
    (index : Fin source → Fin target)
    (hlt : target < source) :
    ∃ pair, numericFirstCollisionProgram.run
      (List.ofFn fun port => (index port).val) = some pair := by
  obtain ⟨first, second, hne, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt index (by simpa using hlt)
  let row := List.ofFn fun port : Fin source => (index port).val
  let selectedFirst : Fin row.length :=
    ⟨first.val, by simpa only [row, List.length_ofFn] using first.isLt⟩
  let selectedSecond : Fin row.length :=
    ⟨second.val, by simpa only [row, List.length_ofFn] using second.isLt⟩
  have hselectedDistinct : selectedFirst ≠ selectedSecond := by
    intro h
    have hval : first.val = second.val := by
      simpa only [selectedFirst, selectedSecond] using
        congrArg Fin.val h
    exact hne (Fin.ext hval)
  have hselectedEqual : row.get selectedFirst =
      row.get selectedSecond := by
    change row[first.val]'selectedFirst.isLt =
      row[second.val]'selectedSecond.isLt
    dsimp only [row]
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact congrArg Fin.val heq
  exact numericFirstCollisionProgram_exists row
    ⟨selectedFirst, selectedSecond, hselectedDistinct, hselectedEqual⟩

/-- The compiled first route is exactly the finite coordinate route
at a genuinely equal-valued pair. In particular its shortened row is
the numeric table of a surjective reduced map. -/
theorem numericIdentificationFirstStepProgram_surjective
    {left target : ℕ}
    (index : Fin (left + 2) → Fin target)
    (hlt : target < left + 2) :
    ∃ first second : Fin (left + 2),
      first ≠ second ∧ index first = index second ∧
      numericIdentificationFirstStepProgram.run
          (List.ofFn fun port => (index port).val) =
        (List.ofFn (fun port : Fin (left + 2) =>
          (deterministicReductionRoute left first second port).val),
         List.ofFn (fun earlier : Fin (left + 1) =>
           (deterministicReducedIndex left target index
             first second earlier).val)) := by
  let row := List.ofFn fun port : Fin (left + 2) =>
    (index port).val
  obtain ⟨pair, hpair⟩ :=
    numericFirstCollisionProgram_surjective index hlt
  have hpairRow : numericFirstCollisionProgram.run row =
      some pair := hpair
  obtain ⟨hi, hj, hne, hequal, hfirstRow, hsecondRow⟩ :=
    numericFirstCollisionProgram_sound row pair hpairRow
  let first : Fin (left + 2) := ⟨pair.1.1,
    by simpa only [row, List.length_ofFn] using hi⟩
  let second : Fin (left + 2) := ⟨pair.2.1,
    by simpa only [row, List.length_ofFn] using hj⟩
  have hdistinct : first ≠ second := by
    intro h
    exact hne (congrArg Fin.val h)
  have hlabelFirst : (index first).val = pair.1.2 := by
    change row[pair.1.1]? = some pair.1.2 at hfirstRow
    rw [List.getElem?_eq_getElem hi] at hfirstRow
    have h := Option.some.inj hfirstRow
    change (List.ofFn fun port : Fin (left + 2) =>
      (index port).val)[pair.1.1] = pair.1.2 at h
    rw [List.getElem_ofFn] at h
    exact h
  have hlabelSecond : (index second).val = pair.2.2 := by
    change row[pair.2.1]? = some pair.2.2 at hsecondRow
    rw [List.getElem?_eq_getElem hj] at hsecondRow
    have h := Option.some.inj hsecondRow
    change (List.ofFn fun port : Fin (left + 2) =>
      (index port).val)[pair.2.1] = pair.2.2 at h
    rw [List.getElem_ofFn] at h
    exact h
  have hsame : index first = index second := by
    apply Fin.ext
    exact hlabelFirst.trans (hequal.trans hlabelSecond.symm)
  refine ⟨first, second, hdistinct, hsame, ?_⟩
  rw [numericIdentificationFirstStepProgram_run]
  unfold numericIdentificationFirstStep
  rw [hpairRow]
  change numericIdentificationRouteStep row first.val second.val = _
  rw [numericIdentificationRouteStep_ofFn]
  rfl

end SymPlGH.Bridge
