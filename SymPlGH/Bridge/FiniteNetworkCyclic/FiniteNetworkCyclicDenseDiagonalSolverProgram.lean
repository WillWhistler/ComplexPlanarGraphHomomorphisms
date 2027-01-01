module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDenseDiagonalSemantics
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDenseDiagonalZeroTailProgram
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Exact solver for a supplied rectangular Smith diagonal

The physical zero-tail check and scalar lookup are both source-paid.
For a valid diagonal-profile input, a successful output describes
exactly the canonical solutions of the original dense system.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicDenseDiagonalSolverProgram.N := natBitEncoding
open FiniteNetworkCyclicDenseDiagonalSolverProgram
abbrev FiniteNetworkCyclicDenseDiagonalSolverProgram.DenseRow :=
  prodBitEncoding (listBitEncoding N) N
abbrev FiniteNetworkCyclicDenseDiagonalSolverProgram.SystemEncoding :=
  prodBitEncoding unaryNatBitEncoding
    (listBitEncoding DenseRow)

/-- Source-paid zero-tail guard followed by scalar lookup and coset
printing for a supplied physical diagonal system. -/
noncomputable def denseDiagonalSolverProgram
    (modulus : ℕ) (hpositive : 0 < modulus) :
    Program DenseSystemWord (Option CosetWord)
      SystemEncoding (optionBitEncoding cosetEncoding) := by
  let I := SystemEncoding
  let O := optionBitEncoding cosetEncoding
  let tail : Program DenseSystemWord Bool I boolBitEncoding :=
    denseDiagonalZeroTailProgram
  let looked : Program DenseSystemWord (Option CosetWord) I O :=
    (diagonalScalarLookupProgram modulus hpositive).comp
      (denseDiagonalEquationsProgram modulus hpositive)
  let failed : Program DenseSystemWord (Option CosetWord) I O :=
    constant I O none
  exact (selectByBool O).comp
    (tail.fanout (looked.fanout failed))

/-- The diagonal solver program returns the scalar lookup solution of the diagonal equations if the
    system has a zero tail and `none` otherwise. -/
@[simp] theorem denseDiagonalSolverProgram_run
    (modulus : ℕ) (hpositive : 0 < modulus)
    (system : DenseSystemWord) :
    (denseDiagonalSolverProgram modulus hpositive).run system =
      if denseDiagonalZeroTailProgram.run system then
        (diagonalScalarLookupProgram modulus hpositive).run
          (denseDiagonalEquations modulus hpositive system)
      else none := by
  simp [denseDiagonalSolverProgram]

/-- A framed diagonal table has a numeric solution exactly when its
coordinate function has a canonical solution. -/
private theorem diagonalList_hasSolution_iff
    (modulus : ℕ)
    (equations : List (Fin modulus × Fin modulus)) :
    (∃ labels : List ℕ,
        DiagonalListSolution modulus equations labels) ↔
      ∃ values : Fin equations.length → Fin modulus,
        DiagonalSolution modulus equations.length
          (fun coordinate => equations[coordinate.val].1)
          (fun coordinate => equations[coordinate.val].2)
          values := by
  classical
  constructor
  · rintro ⟨labels, hlength, hcanonical, hrows⟩
    have hbound (coordinate : Fin equations.length) :
        labels[coordinate.val]?.getD 0 < modulus := by
      have hindex : coordinate.val < labels.length := by
        simp [hlength]
      rw [List.getElem?_eq_getElem hindex]
      exact hcanonical _ (List.getElem_mem hindex)
    let values : Fin equations.length → Fin modulus :=
      fun coordinate =>
        ⟨labels[coordinate.val]?.getD 0, hbound coordinate⟩
    refine ⟨values, ?_⟩
    intro coordinate
    exact hrows coordinate
  · rintro ⟨values, hvalues⟩
    let labels : List ℕ :=
      List.ofFn fun coordinate : Fin equations.length =>
        (values coordinate).val
    refine ⟨labels, by simp [labels], ?_, ?_⟩
    · intro value hmem
      obtain ⟨coordinate, rfl⟩ := List.mem_ofFn.mp hmem
      exact (values coordinate).isLt
    · intro coordinate
      simpa [labels] using hvalues coordinate

/-- A complete framed scalar lookup rejects exactly when its table
has no canonical numeric solution. -/
private theorem diagonalScalarLookupProgram_none_iff_no_list_solution
    (modulus : ℕ) (hpositive : 0 < modulus)
    (equations : List (Fin modulus × Fin modulus)) :
    (diagonalScalarLookupProgram modulus hpositive).run
        equations = none ↔
      ¬ ∃ labels : List ℕ,
        DiagonalListSolution modulus equations labels := by
  let coefficients : Fin equations.length → Fin modulus :=
    fun coordinate => equations[coordinate.val].1
  let targets : Fin equations.length → Fin modulus :=
    fun coordinate => equations[coordinate.val].2
  have hinput :
      (List.ofFn fun coordinate : Fin equations.length =>
        (coefficients coordinate, targets coordinate)) = equations := by
    change (List.ofFn fun coordinate : Fin equations.length =>
      equations[coordinate.val]) = equations
    exact List.ofFn_getElem
  rw [← hinput,
    diagonalScalarLookupProgram_none_iff_no_solution]
  simpa [coefficients, targets] using
    not_congr (diagonalList_hasSolution_iff modulus equations).symm

/-- On a valid physical Smith diagonal, the guarded source-paid
machine rejects exactly when there is no canonical solution. -/
theorem denseDiagonalSolverProgram_none_iff_no_solution
    (modulus : ℕ) (hpositive : 0 < modulus)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (hprofile : DenseDiagonalProfile system) :
    (denseDiagonalSolverProgram modulus hpositive).run system = none ↔
      ¬ ∃ labels : List ℕ,
        DenseSystemSolution modulus system labels := by
  rw [denseDiagonalSolverProgram_run]
  cases htailBool : denseDiagonalZeroTailProgram.run system with
  | false =>
    have hnotTail : ¬ DenseDiagonalZeroTail system := by
      intro htail
      have htrue :=
        (denseDiagonalZeroTailProgram_run_iff system).2 htail
      rw [htailBool] at htrue
      cases htrue
    simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
    rintro ⟨labels, hsolution⟩
    exact hnotTail
      ((denseDiagonal_solution_iff modulus system hvalid
        hprofile labels).1 hsolution).1
  | true =>
    have htail : DenseDiagonalZeroTail system :=
      (denseDiagonalZeroTailProgram_run_iff system).1 htailBool
    simp only [↓reduceIte]
    rw [diagonalScalarLookupProgram_none_iff_no_list_solution]
    constructor
    · intro hno ⟨labels, hsolution⟩
      exact hno ⟨labels,
        ((denseDiagonal_solution_iff modulus system hvalid
          hprofile labels).1 hsolution).2⟩
    · intro hno ⟨labels, hdiagonal⟩
      exact hno ⟨labels,
        (denseDiagonal_solution_iff modulus system hvalid
          hprofile labels).2 ⟨htail, hdiagonal⟩⟩

/-- Every successful result has exactly the declared width and is a
canonical bounded coset. -/
theorem denseDiagonalSolverProgram_someValid
    (modulus : ℕ) (hpositive : 0 < modulus)
    (system : DenseSystemWord) (coset : CosetWord)
    (hrun : (denseDiagonalSolverProgram modulus hpositive).run
      system = some coset) :
    coset.1 = system.1 ∧ CosetValid modulus coset := by
  rw [denseDiagonalSolverProgram_run] at hrun
  cases htail : denseDiagonalZeroTailProgram.run system with
  | false => simp [htail] at hrun
  | true =>
    simp only [htail, ↓reduceIte] at hrun
    have hvalid := diagonalScalarLookupProgram_someValid
      modulus hpositive
      (denseDiagonalEquations modulus hpositive system)
      coset hrun
    simpa using hvalid

/-- Every successful output represents exactly the canonical numeric
solutions of a valid physical diagonal system. -/
theorem denseDiagonalSolverProgram_someExact
    (modulus : ℕ) (hpositive : 0 < modulus)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (hprofile : DenseDiagonalProfile system)
    (coset : CosetWord)
    (hrun : (denseDiagonalSolverProgram modulus hpositive).run
      system = some coset)
    (labels : List ℕ) :
    CosetContains modulus coset labels ↔
      DenseSystemSolution modulus system labels := by
  rw [denseDiagonalSolverProgram_run] at hrun
  cases htailBool : denseDiagonalZeroTailProgram.run system with
  | false => simp [htailBool] at hrun
  | true =>
    simp only [htailBool, ↓reduceIte] at hrun
    have htail : DenseDiagonalZeroTail system :=
      (denseDiagonalZeroTailProgram_run_iff system).mp htailBool
    have hscalar := diagonalScalarLookupProgram_someExact
      modulus hpositive
      (denseDiagonalEquations modulus hpositive system)
      coset hrun labels
    rw [denseDiagonal_solution_iff modulus system hvalid
      hprofile labels]
    simpa [htail] using hscalar

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
