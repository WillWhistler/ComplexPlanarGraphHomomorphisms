module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedZeroSolver
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedSmithContract
public import SymPlGH.Complexity.Structured.OptionSome

/-!
# Complete dimension-paid solver over the one-element cyclic ring

The unary variable frame pays for the printed zero vector. Every valid
system modulo one has exactly that vector as its canonical solution.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSizedUnitSolver.N := natBitEncoding
open FiniteNetworkCyclicSizedUnitSolver
abbrev FiniteNetworkCyclicSizedUnitSolver.Rows := listBitEncoding
  (prodBitEncoding (listBitEncoding (prodBitEncoding N N)) N)
noncomputable abbrev FiniteNetworkCyclicSizedUnitSolver.Input := sizedSystemEncoding

/-- Print one canonical zero residue for every unary variable marker. -/
noncomputable def cyclicSizedUnitZeroWordProgram :
    Program ℕ (List ℕ) unaryNatBitEncoding
      (listBitEncoding N) :=
  (mapFramedList (constant unitBitEncoding N 0)).comp unaryMarkers

/-- The zero word program writes `count` zeros. -/
@[simp] theorem cyclicSizedUnitZeroWordProgram_run (count : ℕ) :
    cyclicSizedUnitZeroWordProgram.run count =
      List.replicate count 0 := by
  simp [cyclicSizedUnitZeroWordProgram, unaryMarkers]

/-- The unique canonical modular-one coset in the declared dimension. -/
def unitCoset (count : ℕ) : CosetWord :=
  (count, (List.replicate count 0, []))

/-- The unit coset is valid modulo one. -/
theorem unitCoset_valid (count : ℕ) :
    CosetValid 1 (unitCoset count) := by
  simp [CosetValid, unitCoset]

/-- A canonical labelling modulo one is all zeros. -/
theorem canonical_unit_labels (labels : List ℕ)
    (hbound : ∀ value ∈ labels, value < 1) :
    labels = List.replicate labels.length 0 := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    have hzero : labels[index] = 0 := by
      have := hbound labels[index] (List.getElem_mem hleft)
      omega
    simp [hzero]

/-- The unit coset contains exactly the zero labelling. -/
theorem unitCoset_contains_iff (count : ℕ)
    (labels : List ℕ) :
    CosetContains 1 (unitCoset count) labels ↔
      labels = List.replicate count 0 := by
  constructor
  · intro h
    rw [canonical_unit_labels labels h.2.2.1, h.2.1]
    rfl
  · intro h
    subst labels
    refine ⟨unitCoset_valid count, by simp [unitCoset],
      by simp, [], by simp [unitCoset], by simp, ?_⟩
    intro coordinate
    simp [unitCoset]

/-- A labelling solves a system modulo one exactly when the system is valid and the labelling is
    zero. -/
theorem unitSystem_solution_iff (system : SystemWord)
    (labels : List ℕ) :
    SystemSolution 1 system labels ↔
      SystemValid 1 system ∧
        labels = List.replicate system.1 0 := by
  constructor
  · intro h
    exact ⟨h.1,
      (canonical_unit_labels labels h.2.2.1).trans
        (by rw [h.2.1])⟩
  · rintro ⟨hvalid, rfl⟩
    refine ⟨hvalid, by simp, by simp, ?_⟩
    intro row hrow
    have htarget : row.2 = 0 := by
      have := (hvalid.2 row hrow).1
      omega
    simp [htarget]

/-- A source-paid exact solver for the fixed one-element cyclic ring. -/
noncomputable def cyclicSizedUnitSolverProgram :
    Program SystemWord (Option CosetWord) Input
      (optionBitEncoding cosetEncoding) := by
  let count : Program _ ℕ Input unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Rows
  let binaryCount : Program _ ℕ Input N :=
    unaryToBinary.comp count
  let zeros : Program _ (List ℕ) Input
      (listBitEncoding N) :=
    cyclicSizedUnitZeroWordProgram.comp count
  let generators : Program _ (List (List ℕ)) Input
      (listBitEncoding (listBitEncoding N)) :=
    constant Input (listBitEncoding (listBitEncoding N)) []
  let coset : Program _ CosetWord Input cosetEncoding :=
    binaryCount.fanout (zeros.fanout generators)
  let present := (optionSome cosetEncoding).comp coset
  let absent := constant Input
    (optionBitEncoding cosetEncoding) none
  exact (selectByBool (optionBitEncoding cosetEncoding)).comp
    ((cyclicSizedSystemValidProgram 1).fanout
      (present.fanout absent))

/-- The unit solver returns the unit coset on valid systems. -/
@[simp] theorem cyclicSizedUnitSolverProgram_run
    (system : SystemWord) :
    cyclicSizedUnitSolverProgram.run system =
      if (cyclicSizedSystemValidProgram 1).run system then
        some (unitCoset system.1) else none := by
  simp [cyclicSizedUnitSolverProgram, unitCoset]

/-- The machine decides feasibility and prints the exact canonical
solution coset for every input, including malformed systems. -/
noncomputable def cyclicSizedUnitSolver : SizedSolver 1 where
  positive := by decide
  solve := cyclicSizedUnitSolverProgram
  noneIff := by
    intro system
    rw [cyclicSizedUnitSolverProgram_run]
    by_cases hvalid : SystemValid 1 system
    · have hcheck := (cyclicSizedSystemValidProgram_run_iff
        1 system).2 hvalid
      simp [hcheck, hvalid, unitSystem_solution_iff]
    · have hcheck :
          (cyclicSizedSystemValidProgram 1).run system = false := by
        cases h : (cyclicSizedSystemValidProgram 1).run system with
        | false => rfl
        | true =>
            exact False.elim (hvalid
              ((cyclicSizedSystemValidProgram_run_iff 1 system).1 h))
      simp [hcheck, hvalid, unitSystem_solution_iff]
  someValid := by
    intro system coset hrun
    rw [cyclicSizedUnitSolverProgram_run] at hrun
    split at hrun
    · cases hrun
      exact ⟨rfl, unitCoset_valid system.1⟩
    · cases hrun
  someExact := by
    intro system coset hrun labels
    rw [cyclicSizedUnitSolverProgram_run] at hrun
    split at hrun
    · rename_i hcheck
      cases hrun
      have hvalid : SystemValid 1 system :=
        (cyclicSizedSystemValidProgram_run_iff 1 system).1 hcheck
      rw [unitCoset_contains_iff,
        unitSystem_solution_iff]
      exact (and_iff_right hvalid).symm
    · cases hrun

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
