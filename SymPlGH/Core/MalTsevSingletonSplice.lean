module

public import SymPlGH.Core.MalTsevSplice

/-!
# Building a Mal'tsev table by singleton rectangular splices

The finite step in Liu–Meng, arXiv:2608.14845, Lemma 7.4
starts with the third projection and fixes the strict cells
(a,b,b) one at a time. Each step uses rectangularity of a
projection to the already fixed cells and one new cell. This
module isolates that finite combinatorial argument.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical

/-- Evaluation of an operation at one triple of arguments. -/
def operationAt {D : Type*}
    (operation : D → D → D → D)
    (triple : OperationTriple D) : D :=
  operation triple.1 triple.2.1 triple.2.2

/-- The cell set on which the Mal'tsev identity reads the third
argument. -/
noncomputable def malTsevLeftCells
    (D : Type*) [Fintype D] :
    Finset (OperationTriple D) :=
  Finset.univ.filter (fun triple =>
    triple.1 = triple.2.1)

/-- The strict cells on which the second Mal'tsev identity reads
the first argument. Diagonal cells are already in the left set. -/
noncomputable def malTsevStrictRightCells
    (D : Type*) [Fintype D] :
    Finset (OperationTriple D) :=
  Finset.univ.filter (fun triple =>
    triple.2.1 = triple.2.2 ∧
      triple.1 ≠ triple.2.1)

/-- The fourth-corner property for operation tables restricted to
a finite set of cells and one selected cell. -/
def IsSingletonRectangularOperationTable
    {D : Type*}
    (table : (D → D → D → D) → Prop)
    (fixed : Finset (OperationTriple D))
    (cell : OperationTriple D) : Prop :=
  ∀ first second third,
    table first → table second → table third →
    (∀ triple ∈ fixed,
      operationAt second triple =
        operationAt third triple) →
    operationAt first cell = operationAt second cell →
      ∃ fourth, table fourth ∧
        (∀ triple ∈ fixed,
          operationAt fourth triple =
            operationAt first triple) ∧
        operationAt fourth cell = operationAt third cell

/-- The minor that repeats its second argument. Preservation of
a relation is closed under this minor. -/
def repeatSecondMinor {D : Type*}
    (operation : D → D → D → D) :
    D → D → D → D :=
  fun x y _ => operation x y y

/-- A polymorphism remains one after its second and third inputs
are identified. -/
theorem PreservesRelation.repeatSecondMinor
    {D : Type*} {arity : ℕ}
    {relation : (Fin arity → D) → Prop}
    {operation : D → D → D → D}
    (hpreserves : PreservesRelation operation relation) :
    PreservesRelation
      (repeatSecondMinor operation) relation := by
  intro first second third hfirst hsecond _
  exact hpreserves first second second
    hfirst hsecond hsecond

/-- Singleton rectangularity of every finite coordinate projection,
together with closure under the repeat-second minor, produces a
Mal'tsev operation among the admitted operation tables. -/
theorem exists_malTsev_in_of_singleton_rectangular
    {D : Type*} [Fintype D]
    (table : (D → D → D → D) → Prop)
    (hfirst : table firstProjection)
    (hthird : table thirdProjection)
    (hminor : ∀ operation,
      table operation →
        table (repeatSecondMinor operation))
    (hcorner : ∀ fixed cell,
      IsSingletonRectangularOperationTable
        table fixed cell) :
    ∃ operation : D → D → D → D,
      table operation ∧ IsMalTsev operation := by
  classical
  let left := malTsevLeftCells D
  let right := malTsevStrictRightCells D
  have hbuild (selected : Finset (OperationTriple D))
      (hselected : selected ⊆ right) :
      ∃ operation, table operation ∧
        (∀ triple ∈ left,
          operationAt operation triple = triple.2.2) ∧
        (∀ triple ∈ selected,
          operationAt operation triple = triple.1) := by
    induction selected using Finset.induction_on with
    | empty =>
        refine ⟨thirdProjection, hthird, ?_, ?_⟩
        · intro triple _
          rfl
        · simp
    | @insert cell selected hnot ih =>
        have hrest : selected ⊆ right := by
          intro triple hmem
          exact hselected (Finset.mem_insert_of_mem hmem)
        obtain ⟨operation, htable, hleft, hfixed⟩ :=
          ih hrest
        let fixed := left ∪ selected
        let minor := repeatSecondMinor operation
        have hminorTable : table minor :=
          hminor operation htable
        have hminorFixed (triple : OperationTriple D)
            (hmem : triple ∈ fixed) :
            operationAt minor triple =
              operationAt (firstProjection (D := D)) triple := by
          rcases Finset.mem_union.mp hmem with hleftMem | hrightMem
          · have heq : triple.1 = triple.2.1 :=
              (Finset.mem_filter.mp hleftMem).2
            have hdiag : (triple.1, triple.1, triple.1) ∈ left := by
              simp [left, malTsevLeftCells]
            have hvalue := hleft _ hdiag
            simpa [operationAt, minor, repeatSecondMinor,
              firstProjection, heq] using hvalue
          · have hright : triple ∈ right := hrest hrightMem
            have heq : triple.2.1 = triple.2.2 :=
              (Finset.mem_filter.mp hright).2.1
            have hvalue := hfixed triple hrightMem
            simpa [operationAt, minor, repeatSecondMinor,
              firstProjection, heq] using hvalue
        have hcellRight : cell ∈ right :=
          hselected (Finset.mem_insert_self cell selected)
        have hcellEq : cell.2.1 = cell.2.2 :=
          (Finset.mem_filter.mp hcellRight).2.1
        have hcellMinor :
            operationAt operation cell =
              operationAt minor cell := by
          dsimp [operationAt, minor, repeatSecondMinor]
          rw [hcellEq]
        obtain ⟨next, hnext, hkeep, hnew⟩ :=
          hcorner fixed cell operation minor
            (firstProjection (D := D))
            htable hminorTable hfirst
            hminorFixed hcellMinor
        refine ⟨next, hnext, ?_, ?_⟩
        · intro triple hleftMem
          rw [hkeep triple
            (Finset.mem_union_left selected hleftMem)]
          exact hleft triple hleftMem
        · intro triple hmem
          rcases Finset.mem_insert.mp hmem with heq | hmem
          · subst triple
            simpa only [operationAt, firstProjection] using hnew
          · rw [hkeep triple
              (Finset.mem_union_right left hmem)]
            exact hfixed triple hmem
  obtain ⟨operation, htable, hleft, hright⟩ :=
    hbuild right (Finset.Subset.rfl)
  refine ⟨operation, htable, ?_⟩
  constructor
  · intro x y
    have hcell : (x, x, y) ∈ left := by
      simp [left, malTsevLeftCells]
    exact hleft _ hcell
  · intro x y
    by_cases hxy : x = y
    · subst y
      have hcell : (x, x, x) ∈ left := by
        simp [left, malTsevLeftCells]
      exact hleft _ hcell
    · have hcell : (x, y, y) ∈ right := by
        simp [right, malTsevStrictRightCells, hxy]
      exact hright _ hcell

end SymPlGH
