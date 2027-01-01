module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedSmithContract
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed validity scan for dimension-paid cyclic systems

The fixed-modulus solver first checks every numeric target,
coefficient, and variable index. The scan is a standard-TM2 program
over the complete framed equation word, including empty systems and
repeated variable entries.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSizedValidityProgram.N := natBitEncoding
open FiniteNetworkCyclicSizedValidityProgram
abbrev FiniteNetworkCyclicSizedValidityProgram.Pair := prodBitEncoding N N
abbrev FiniteNetworkCyclicSizedValidityProgram.Terms := listBitEncoding Pair
abbrev FiniteNetworkCyclicSizedValidityProgram.Equation := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicSizedValidityProgram.Equations := listBitEncoding Equation

/-- Check one term against a binary variable count and the fixed
cyclic modulus. -/
noncomputable def cyclicTermValidProgram (modulus : ℕ) :
    Program (ℕ × (ℕ × ℕ)) Bool
      (prodBitEncoding N Pair) boolBitEncoding := by
  let In := prodBitEncoding N Pair
  let count : Program _ ℕ In N := projectFirst N Pair
  let term : Program _ (ℕ × ℕ) In Pair :=
    projectSecond N Pair
  let index : Program _ ℕ In N :=
    (projectFirst N N).comp term
  let coefficient : Program _ ℕ In N :=
    (projectSecond N N).comp term
  let fixed : Program _ ℕ In N :=
    constant In N modulus
  let indexValid : Program _ Bool In boolBitEncoding :=
    lessThan.comp (index.fanout count)
  let coefficientValid : Program _ Bool In boolBitEncoding :=
    lessThan.comp (coefficient.fanout fixed)
  exact andBoolProgram.comp
    (indexValid.fanout coefficientValid)

/-- A term is valid when its index is less than the count and its coefficient less than the
    modulus. -/
@[simp] theorem cyclicTermValidProgram_run
    (modulus count : ℕ) (term : ℕ × ℕ) :
    (cyclicTermValidProgram modulus).run (count, term) =
      (decide (term.1 < count) &&
        decide (term.2 < modulus)) := by
  rfl

/-- Check a complete sparse row, preserving the declared variable
count across the framed term scan. -/
noncomputable def cyclicRowValidProgram (modulus : ℕ) :
    Program (ℕ × (List (ℕ × ℕ) × ℕ)) Bool
      (prodBitEncoding N Equation) boolBitEncoding := by
  let In := prodBitEncoding N Equation
  let count : Program _ ℕ In N := projectFirst N Equation
  let row : Program _ (List (ℕ × ℕ) × ℕ) In Equation :=
    projectSecond N Equation
  let terms : Program _ (List (ℕ × ℕ)) In Terms :=
    (projectFirst Terms N).comp row
  let target : Program _ ℕ In N :=
    (projectSecond Terms N).comp row
  let fixed : Program _ ℕ In N :=
    constant In N modulus
  let targetValid : Program _ Bool In boolBitEncoding :=
    lessThan.comp (target.fanout fixed)
  let termBits : Program _ (List Bool) In
      (listBitEncoding boolBitEncoding) :=
    (retainedWordRow
      (cyclicTermValidProgram modulus)).comp
        (count.fanout terms)
  let termsValid : Program _ Bool In boolBitEncoding :=
    allBoolFramedListProgram.comp termBits
  exact andBoolProgram.comp
    (targetValid.fanout termsValid)

/-- A row is valid exactly when its target and all its terms are in range. -/
theorem cyclicRowValidProgram_run_iff
    (modulus count : ℕ)
    (row : List (ℕ × ℕ) × ℕ) :
    (cyclicRowValidProgram modulus).run
      (count, row) = true ↔
      row.2 < modulus ∧
        ∀ term ∈ row.1,
          term.1 < count ∧ term.2 < modulus := by
  simp only [cyclicRowValidProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run,
    projectSecond_run, constant_run,
    lessThan_run, retainedWordRow_run,
    cyclicTermValidProgram_run,
    andBoolProgram_run]
  rw [Bool.and_eq_true, decide_eq_true_eq,
    allBoolFramedListProgram_eq_true_iff]
  simp only [List.mem_map]
  constructor
  · rintro ⟨htarget, hbits⟩
    refine ⟨htarget, ?_⟩
    intro term hterm
    simpa using hbits _ ⟨term, hterm, rfl⟩
  · rintro ⟨htarget, hterms⟩
    refine ⟨htarget, ?_⟩
    intro bit hbit
    obtain ⟨term, hterm, rfl⟩ := hbit
    simpa using hterms term hterm

/-- Check the positive modulus and every row of a dimension-paid
system. -/
noncomputable def cyclicSizedSystemValidProgram
    (modulus : ℕ) :
    Program SystemWord Bool sizedSystemEncoding
      boolBitEncoding := by
  let In := sizedSystemEncoding
  let unaryCount : Program _ ℕ In unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Equations
  let count : Program _ ℕ In N :=
    unaryToBinary.comp unaryCount
  let rows : Program _ (List (List (ℕ × ℕ) × ℕ))
      In Equations :=
    projectSecond unaryNatBitEncoding Equations
  let rowBits : Program _ (List Bool) In
      (listBitEncoding boolBitEncoding) :=
    (retainedWordRow
      (cyclicRowValidProgram modulus)).comp
        (count.fanout rows)
  let allRows : Program _ Bool In boolBitEncoding :=
    allBoolFramedListProgram.comp rowBits
  let positive : Program _ Bool In boolBitEncoding :=
    constant In boolBitEncoding (decide (0 < modulus))
  exact andBoolProgram.comp
    (positive.fanout allRows)

/-- The validity program accepts exactly the valid sized cyclic systems. -/
theorem cyclicSizedSystemValidProgram_run_iff
    (modulus : ℕ) (system : SystemWord) :
    (cyclicSizedSystemValidProgram modulus).run
      system = true ↔
      SystemValid modulus system := by
  simp only [cyclicSizedSystemValidProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    unaryToBinary_run, retainedWordRow_run,
    constant_run, andBoolProgram_run]
  rw [Bool.and_eq_true, decide_eq_true_eq,
    allBoolFramedListProgram_eq_true_iff]
  constructor
  · rintro ⟨hpositive, hrows⟩
    refine ⟨hpositive, ?_⟩
    intro row hrow
    exact (cyclicRowValidProgram_run_iff modulus
      system.1 row).1
        (hrows _ (List.mem_map.mpr
          ⟨row, hrow, rfl⟩))
  · rintro ⟨hpositive, hrows⟩
    refine ⟨hpositive, ?_⟩
    intro bit hbit
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hbit
    exact (cyclicRowValidProgram_run_iff modulus
      system.1 row).2 (hrows row hrow)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
