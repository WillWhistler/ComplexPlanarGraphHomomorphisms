module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDiagonalCosetPrinter
public import SymPlGH.Complexity.Structured.FramedOptionCompact
public import SymPlGH.Complexity.Structured.OptionSome

/-!
# Source-paid scalar lookup along a diagonal

Every coefficient and target is a canonical residue for one fixed
positive modulus. The program looks up each scalar affine coset,
rejects a failed row, and prints the complete diagonal `CosetWord`.
The finite table is compiled into the machine for the fixed modulus.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicDiagonalLookupProgram.N := natBitEncoding
open FiniteNetworkCyclicDiagonalLookupProgram
abbrev F_finiteNetworkCyclicDiagonalLookupProgram (modulus : ℕ) := finBitEncoding modulus
abbrev FiniteNetworkCyclicDiagonalLookupProgram.Pair (modulus : ℕ) :=
  prodBitEncoding (F_finiteNetworkCyclicDiagonalLookupProgram modulus) (F_finiteNetworkCyclicDiagonalLookupProgram modulus)
abbrev FiniteNetworkCyclicDiagonalLookupProgram.Pairs (modulus : ℕ) :=
  listBitEncoding (Pair modulus)
abbrev OptionPairs (modulus : ℕ) :=
  listBitEncoding (optionBitEncoding (Pair modulus))

private theorem filterMap_length_eq_iff
    {α β : Type} (items : List α) (lookup : α → Option β) :
    (items.filterMap lookup).length = items.length ↔
      ∀ item ∈ items, (lookup item).isSome = true := by
  simp

/-- Semantic result of the fixed-table lookup and framed compaction. -/
noncomputable def diagonalScalarLookupWord
    (modulus : ℕ) (hpositive : 0 < modulus)
    (equations : List (Fin modulus × Fin modulus)) :
    Option CosetWord :=
  let looked := equations.map fun row =>
    scalarEquationCoset modulus hpositive row.1 row.2
  let present := looked.filterMap id
  if ∀ row ∈ equations,
      (scalarEquationCoset modulus hpositive row.1 row.2).isSome = true then
    some (diagonalCosetPairsWord modulus present)
  else none

/-- Standard TM2 lookup of all scalar rows, exact failure detection
by compacted-frame length, and source-paid diagonal coset printing. -/
noncomputable def diagonalScalarLookupProgram
    (modulus : ℕ) (hpositive : 0 < modulus) :
    Program (List (Fin modulus × Fin modulus)) (Option CosetWord)
      (Pairs modulus) (optionBitEncoding cosetEncoding) := by
  let lookup : Program _ (List (Option (Fin modulus × Fin modulus)))
      (Pairs modulus) (OptionPairs modulus) :=
    mapFramedList (scalarEquationCosetProgram modulus hpositive)
  let default : Fin modulus := ⟨0, hpositive⟩
  let present : Program _ (List (Fin modulus × Fin modulus))
      (Pairs modulus) (Pairs modulus) :=
    (compactOptionFramedList (Pair modulus)
      (default, default)).comp lookup
  let count : Program _ ℕ (Pairs modulus) N :=
    unaryToBinary.comp
      (framedListLengthUnary (Pair modulus))
  let presentCount : Program _ ℕ (Pairs modulus) N :=
    count.comp present
  let all_present : Program _ Bool (Pairs modulus) boolBitEncoding :=
    equal.comp (count.fanout presentCount)
  let printed : Program _ CosetWord (Pairs modulus)
      cosetEncoding :=
    (diagonalCosetPairsProgram modulus).comp present
  let success : Program _ (Option CosetWord) (Pairs modulus)
      (optionBitEncoding cosetEncoding) :=
    (optionSome cosetEncoding).comp printed
  let failure : Program _ (Option CosetWord) (Pairs modulus)
      (optionBitEncoding cosetEncoding) :=
    constant (Pairs modulus) (optionBitEncoding cosetEncoding) none
  exact (selectByBool (optionBitEncoding cosetEncoding)).comp
    (all_present.fanout (success.fanout failure))

/-- The diagonal lookup program computes the optional coset of the diagonal equations. -/
@[simp] theorem diagonalScalarLookupProgram_run
    (modulus : ℕ) (hpositive : 0 < modulus)
    (equations : List (Fin modulus × Fin modulus)) :
    (diagonalScalarLookupProgram modulus hpositive).run equations =
      diagonalScalarLookupWord modulus hpositive equations := by
  simp [diagonalScalarLookupProgram, diagonalScalarLookupWord]
  have hlookupMap :
      (equations.filterMap fun row =>
        (scalarEquationCosetProgram modulus hpositive).run row) =
      (equations.filterMap fun row =>
        scalarEquationCoset modulus hpositive row.1 row.2) := by
    apply List.filterMap_congr rfl
    intro row _
    rcases row with ⟨coefficient, target⟩
    rfl
  rw [hlookupMap]
  have hguard := filterMap_length_eq_iff equations
    (fun row => scalarEquationCoset modulus hpositive row.1 row.2)
  by_cases hall : ∀ row ∈ equations,
      (scalarEquationCoset modulus hpositive row.1 row.2).isSome = true
  · have hlength : equations.length =
        (equations.filterMap fun row =>
          scalarEquationCoset modulus hpositive row.1 row.2).length :=
      (hguard.2 hall).symm
    simp [hlength]
    intro coefficient target hmem
    exact Option.isSome_iff_ne_none.mp
      (hall (coefficient, target) hmem)
  · have hlength : equations.length ≠
        (equations.filterMap fun row =>
          scalarEquationCoset modulus hpositive row.1 row.2).length := by
      intro heq
      exact hall (hguard.1 heq.symm)
    simp [hlength]
    push Not at hall
    obtain ⟨row, hmem, hnot⟩ := hall
    rcases row with ⟨coefficient, target⟩
    cases hresult : scalarEquationCoset modulus hpositive
      coefficient target with
    | none => exact ⟨coefficient, target, hmem, hresult⟩
    | some result => simp [hresult] at hnot

/-- Successful lookup on every coordinate prints the exact diagonal
coset word, including an empty diagonal. -/
theorem diagonalScalarLookupProgram_success
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (coefficients targets offsets generators :
      Fin count → Fin modulus)
    (hlookups : ∀ coordinate : Fin count,
      scalarEquationCoset modulus hpositive
        (coefficients coordinate) (targets coordinate) =
          some (offsets coordinate, generators coordinate)) :
    (diagonalScalarLookupProgram modulus hpositive).run
        (List.ofFn fun coordinate : Fin count =>
          (coefficients coordinate, targets coordinate)) =
      some (diagonalCosetWord modulus count offsets generators) := by
  rw [diagonalScalarLookupProgram_run]
  have houtput :
      (List.ofFn fun coordinate : Fin count =>
        (coefficients coordinate, targets coordinate)).filterMap
          (fun row => scalarEquationCoset modulus hpositive
            row.1 row.2) =
        List.ofFn fun coordinate : Fin count =>
          (offsets coordinate, generators coordinate) := by
    have hmap :
        (List.ofFn fun coordinate : Fin count =>
          (coefficients coordinate, targets coordinate)).map
            (fun row => scalarEquationCoset modulus hpositive
              row.1 row.2) =
          (List.ofFn fun coordinate : Fin count =>
            (offsets coordinate, generators coordinate)).map some := by
      simp only [List.map_ofFn]
      congr 1
      funext coordinate
      exact hlookups coordinate
    calc
      _ = ((List.ofFn fun coordinate : Fin count =>
          (coefficients coordinate, targets coordinate)).map
            (fun row => scalarEquationCoset modulus hpositive
              row.1 row.2)).filterMap id := by
            rw [List.filterMap_map]; rfl
      _ = ((List.ofFn fun coordinate : Fin count =>
          (offsets coordinate, generators coordinate)).map some).filterMap
            id := by rw [hmap]
      _ = _ := by rw [List.filterMap_map]; simp [Function.comp_def]
  have hall : ∀ row ∈
      (List.ofFn fun coordinate : Fin count =>
        (coefficients coordinate, targets coordinate)),
      (scalarEquationCoset modulus hpositive row.1 row.2).isSome =
        true := by
    intro row hrow
    obtain ⟨coordinate, rfl⟩ := List.mem_ofFn.mp hrow
    simp [hlookups coordinate]
  simp [diagonalScalarLookupWord, houtput,
    diagonalCosetPairsWord_ofFn, -List.map_ofFn]
  intro coordinate hnone
  rw [hlookups coordinate] at hnone
  cases hnone

/-- The framed diagonal printer fails exactly when at least one
coordinate's fixed-table scalar lookup fails. -/
theorem diagonalScalarLookupProgram_none_iff
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (coefficients targets : Fin count → Fin modulus) :
    (diagonalScalarLookupProgram modulus hpositive).run
        (List.ofFn fun coordinate : Fin count =>
          (coefficients coordinate, targets coordinate)) = none ↔
      ∃ coordinate : Fin count,
        scalarEquationCoset modulus hpositive
          (coefficients coordinate) (targets coordinate) = none := by
  rw [diagonalScalarLookupProgram_run]
  simp [diagonalScalarLookupWord, List.mem_ofFn]

/-- The fixed-modulus diagonal machine rejects exactly the systems
with no canonical diagonal solution. -/
theorem diagonalScalarLookupProgram_none_iff_no_solution
    (modulus count : ℕ) (hpositive : 0 < modulus)
    (coefficients targets : Fin count → Fin modulus) :
    (diagonalScalarLookupProgram modulus hpositive).run
        (List.ofFn fun coordinate : Fin count =>
          (coefficients coordinate, targets coordinate)) = none ↔
      ¬ ∃ values : Fin count → Fin modulus,
        DiagonalSolution modulus count coefficients targets values := by
  classical
  constructor
  · intro hnone
    obtain ⟨coordinate, hlookup⟩ :=
      (diagonalScalarLookupProgram_none_iff modulus count hpositive
        coefficients targets).1 hnone
    exact diagonal_no_solution_of_scalar_none modulus count
      hpositive coefficients targets coordinate hlookup
  · intro hnosolution
    apply (diagonalScalarLookupProgram_none_iff modulus count
      hpositive coefficients targets).2
    by_contra hnofailure
    have hsome : ∀ coordinate : Fin count,
        ∃ result : Fin modulus × Fin modulus,
          scalarEquationCoset modulus hpositive
            (coefficients coordinate) (targets coordinate) =
              some result := by
      intro coordinate
      cases hresult : scalarEquationCoset modulus hpositive
        (coefficients coordinate) (targets coordinate) with
      | none => exact False.elim (hnofailure ⟨coordinate, hresult⟩)
      | some result => exact ⟨result, rfl⟩
    let offsets : Fin count → Fin modulus := fun coordinate =>
      (Classical.choose (hsome coordinate)).1
    let generators : Fin count → Fin modulus := fun coordinate =>
      (Classical.choose (hsome coordinate)).2
    have hlookups : ∀ coordinate : Fin count,
        scalarEquationCoset modulus hpositive
          (coefficients coordinate) (targets coordinate) =
            some (offsets coordinate, generators coordinate) := by
      intro coordinate
      exact Classical.choose_spec (hsome coordinate)
    apply hnosolution
    refine ⟨offsets, ?_⟩
    intro coordinate
    apply (scalarEquationCosetProgram_numeric_exact modulus
      hpositive (coefficients coordinate) (targets coordinate)
      (offsets coordinate) (generators coordinate)
      (by simpa using hlookups coordinate)
      (offsets coordinate)).2
    refine ⟨⟨0, hpositive⟩, ?_⟩
    simp [Nat.mod_eq_of_lt (offsets coordinate).isLt]

/-- Every successful printed output has the input width and satisfies
the public bounded-coset validity predicate. -/
theorem diagonalScalarLookupProgram_someValid
    (modulus : ℕ) (hpositive : 0 < modulus)
    (equations : List (Fin modulus × Fin modulus))
    (coset : CosetWord)
    (hrun : (diagonalScalarLookupProgram modulus hpositive).run
      equations = some coset) :
    coset.1 = equations.length ∧ CosetValid modulus coset := by
  rw [diagonalScalarLookupProgram_run] at hrun
  unfold diagonalScalarLookupWord at hrun
  split at hrun
  · rename_i hall
    have hcoset := Option.some.inj hrun
    subst coset
    have hlength :=
      (filterMap_length_eq_iff equations
        (fun row => scalarEquationCoset modulus hpositive
          row.1 row.2)).2 hall
    exact ⟨by simp [diagonalCosetPairsWord, hlength],
      diagonalCosetPairsWord_valid modulus hpositive _⟩
  · cases hrun

/-- Canonical numeric solutions of a physically framed diagonal table. -/
def DiagonalListSolution
    (modulus : ℕ)
    (equations : List (Fin modulus × Fin modulus))
    (labels : List ℕ) : Prop :=
  labels.length = equations.length ∧
    (∀ value ∈ labels, value < modulus) ∧
      ∀ coordinate : Fin equations.length,
        (equations[coordinate.val].1.val *
          (labels[coordinate.val]?.getD 0)) % modulus =
            equations[coordinate.val].2.val

/-- Every successful source-paid result is an exact coset of the
canonical numeric solutions of its framed diagonal table. -/
theorem diagonalScalarLookupProgram_someExact
    (modulus : ℕ) (hpositive : 0 < modulus)
    (equations : List (Fin modulus × Fin modulus))
    (coset : CosetWord)
    (hrun : (diagonalScalarLookupProgram modulus hpositive).run
      equations = some coset)
    (labels : List ℕ) :
    CosetContains modulus coset labels ↔
      DiagonalListSolution modulus equations labels := by
  classical
  let coefficients : Fin equations.length → Fin modulus :=
    fun coordinate => equations[coordinate.val].1
  let targets : Fin equations.length → Fin modulus :=
    fun coordinate => equations[coordinate.val].2
  have hsome : ∀ coordinate : Fin equations.length,
      ∃ result : Fin modulus × Fin modulus,
        scalarEquationCoset modulus hpositive
          (coefficients coordinate) (targets coordinate) =
            some result := by
    intro coordinate
    cases hlookup : scalarEquationCoset modulus hpositive
      (coefficients coordinate) (targets coordinate) with
    | none =>
      have hnone :=
        (diagonalScalarLookupProgram_none_iff modulus
          equations.length hpositive coefficients targets).2
            ⟨coordinate, hlookup⟩
      have hinput :
          (List.ofFn fun coordinate : Fin equations.length =>
            (coefficients coordinate, targets coordinate)) =
              equations := by
        change (List.ofFn fun coordinate : Fin equations.length =>
          equations[coordinate.val]) = equations
        exact List.ofFn_getElem
      rw [hinput, hrun] at hnone
      cases hnone
    | some result => exact ⟨result, rfl⟩
  let offsets : Fin equations.length → Fin modulus :=
    fun coordinate => (Classical.choose (hsome coordinate)).1
  let generators : Fin equations.length → Fin modulus :=
    fun coordinate => (Classical.choose (hsome coordinate)).2
  have hlookups : ∀ coordinate : Fin equations.length,
      scalarEquationCoset modulus hpositive
        (coefficients coordinate) (targets coordinate) =
          some (offsets coordinate, generators coordinate) := by
    intro coordinate
    exact Classical.choose_spec (hsome coordinate)
  have hinput :
      (List.ofFn fun coordinate : Fin equations.length =>
        (coefficients coordinate, targets coordinate)) =
          equations := by
    change (List.ofFn fun coordinate : Fin equations.length =>
      equations[coordinate.val]) = equations
    exact List.ofFn_getElem
  have hprinted := diagonalScalarLookupProgram_success modulus
    equations.length hpositive coefficients targets
    offsets generators hlookups
  rw [hinput, hrun] at hprinted
  have hcoset : coset =
      diagonalCosetWord modulus equations.length offsets generators :=
    Option.some.inj hprinted
  rw [hcoset]
  constructor
  · intro hcontains
    have hwidth : labels.length = equations.length :=
      hcontains.2.1
    have hcanonical := hcontains.2.2.1
    have hsolution :=
      (diagonalCosetWord_exact_labels modulus equations.length
        hpositive coefficients targets offsets generators
        hlookups labels hwidth hcanonical).1 hcontains
    exact ⟨hwidth, hcanonical, hsolution⟩
  · rintro ⟨hwidth, hcanonical, hsolution⟩
    exact (diagonalCosetWord_exact_labels modulus equations.length
      hpositive coefficients targets offsets generators
      hlookups labels hwidth hcanonical).2 hsolution

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
