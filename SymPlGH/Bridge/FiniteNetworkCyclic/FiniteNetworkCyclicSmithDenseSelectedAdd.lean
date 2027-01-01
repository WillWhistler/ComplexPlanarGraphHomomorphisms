module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseRowAddition
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseSolution
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithSelectedScaleProgram
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Selected dense row addition with source-encoded controls

The fixed modulus is compiled into the standard TM2. The scalar and
both row indices are binary input fields. The unary dimension and
framed dense rows pay for the output matrix.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSmithDenseSelectedAdd.N := natBitEncoding
open FiniteNetworkCyclicSmithDenseSelectedAdd
abbrev FiniteNetworkCyclicSmithDenseSelectedAdd.NL := listBitEncoding N
abbrev FiniteNetworkCyclicSmithDenseSelectedAdd.Row := prodBitEncoding NL N
abbrev FiniteNetworkCyclicSmithDenseSelectedAdd.Rows := listBitEncoding Row
abbrev FiniteNetworkCyclicSmithDenseSelectedAdd.ScalarRow := prodBitEncoding N Row
abbrev FiniteNetworkCyclicSmithDenseSelectedAdd.Control := prodBitEncoding (prodBitEncoding N N) N
abbrev FiniteNetworkCyclicSmithDenseSelectedAdd.Retained := prodBitEncoding ScalarRow N
abbrev FiniteNetworkCyclicSmithDenseSelectedAdd.Indexed := prodBitEncoding N Row
abbrev FiniteNetworkCyclicSmithDenseSelectedAdd.Cell := prodBitEncoding Retained Indexed
abbrev FiniteNetworkCyclicSmithDenseSelectedAdd.RowInput := prodBitEncoding Control Rows
noncomputable abbrev FiniteNetworkCyclicSmithDenseSelectedAdd.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows
noncomputable abbrev FiniteNetworkCyclicSmithDenseSelectedAdd.SystemInput :=
  prodBitEncoding Control DenseEncoding

/-- The exact selected dense operation, with a total default for an
absent pivot row. -/
def denseSelectedAddSystem (modulus scalar source target : ℕ)
    (system : DenseSystemWord) : DenseSystemWord :=
  (system.1,
    system.2.mapIdx fun index row =>
      if index = target then
        denseAddRow modulus scalar
          (system.2[source]?.getD ([], 0)) row
      else row)

/-- One indexed target row either changes or is copied literally. -/
noncomputable def denseSelectedAddCellProgram (modulus : ℕ) :
    Program (((ℕ × (List ℕ × ℕ)) × ℕ) ×
      (ℕ × (List ℕ × ℕ))) (List ℕ × ℕ) Cell Row := by
  let retained : Program _ ((ℕ × (List ℕ × ℕ)) × ℕ)
      Cell Retained :=
    projectFirst Retained Indexed
  let indexed : Program _ (ℕ × (List ℕ × ℕ))
      Cell Indexed :=
    projectSecond Retained Indexed
  let first : Program _ (ℕ × (List ℕ × ℕ)) Cell ScalarRow :=
    (projectFirst ScalarRow N).comp retained
  let targetIndex : Program _ ℕ Cell N :=
    (projectSecond ScalarRow N).comp retained
  let index : Program _ ℕ Cell N :=
    (projectFirst N Row).comp indexed
  let row : Program _ (List ℕ × ℕ) Cell Row :=
    (projectSecond N Row).comp indexed
  let chosen : Program _ Bool Cell boolBitEncoding :=
    equal.comp (index.fanout targetIndex)
  let updated : Program _ (List ℕ × ℕ) Cell Row :=
    (denseAddRowProgram modulus).comp (first.fanout row)
  exact (selectByBool Row).comp
    (chosen.fanout (updated.fanout row))

/-- The selected addition cell program adds the scaled pivot only to the target row. -/
@[simp] theorem denseSelectedAddCellProgram_run
    (modulus scalar targetIndex index : ℕ)
    (pivot row : List ℕ × ℕ) :
    (denseSelectedAddCellProgram modulus).run
        (((scalar, pivot), targetIndex), (index, row)) =
      if index = targetIndex then
        denseAddRow modulus scalar pivot row
      else row := by
  simp [denseSelectedAddCellProgram]

/-- Select one pivot from the physical row frame and scan the complete
target row frame once. -/
noncomputable def denseSelectedAddRowsProgram (modulus : ℕ) :
    Program (((ℕ × ℕ) × ℕ) × List (List ℕ × ℕ))
      (List (List ℕ × ℕ)) RowInput Rows := by
  let control : Program _ ((ℕ × ℕ) × ℕ) RowInput Control :=
    projectFirst Control Rows
  let rows : Program _ (List (List ℕ × ℕ)) RowInput Rows :=
    projectSecond Control Rows
  let scalarSource : Program _ (ℕ × ℕ) RowInput
      (prodBitEncoding N N) :=
    (projectFirst (prodBitEncoding N N) N).comp control
  let scalar : Program _ ℕ RowInput N :=
    (projectFirst N N).comp scalarSource
  let sourceIndex : Program _ ℕ RowInput N :=
    (projectSecond N N).comp scalarSource
  let targetIndex : Program _ ℕ RowInput N :=
    (projectSecond (prodBitEncoding N N) N).comp control
  let sourceRow : Program _ (List ℕ × ℕ) RowInput Row :=
    (selectFramedListGetD Row ([], 0)).comp
      (sourceIndex.fanout rows)
  let retained : Program _ ((ℕ × (List ℕ × ℕ)) × ℕ)
      RowInput Retained :=
    (scalar.fanout sourceRow).fanout targetIndex
  exact (indexedRetainedWordRow
    (denseSelectedAddCellProgram modulus)).comp
      (retained.fanout rows)

/-- The selected addition program adds the scaled source row to the target row. -/
@[simp] theorem denseSelectedAddRowsProgram_run
    (modulus scalar source target : ℕ)
    (rows : List (List ℕ × ℕ)) :
    (denseSelectedAddRowsProgram modulus).run
        (((scalar, source), target), rows) =
      rows.mapIdx fun index row =>
        if index = target then
          denseAddRow modulus scalar
            (rows[source]?.getD ([], 0)) row
        else row := by
  simp [denseSelectedAddRowsProgram]

/-- The unary dimension is copied, while the row frame carries the
source-encoded selected operation. -/
noncomputable def denseSelectedAddSystemProgram (modulus : ℕ) :
    Program (((ℕ × ℕ) × ℕ) × DenseSystemWord)
      DenseSystemWord SystemInput DenseEncoding := by
  let control : Program _ ((ℕ × ℕ) × ℕ) SystemInput
      Control :=
    projectFirst Control DenseEncoding
  let system : Program _ DenseSystemWord SystemInput
      DenseEncoding :=
    projectSecond Control DenseEncoding
  let count : Program _ ℕ SystemInput unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding Rows).comp system
  let rows : Program _ (List (List ℕ × ℕ)) SystemInput Rows :=
    (projectSecond unaryNatBitEncoding Rows).comp system
  let mapped : Program _ (List (List ℕ × ℕ)) SystemInput Rows :=
    (denseSelectedAddRowsProgram modulus).comp
      (control.fanout rows)
  exact count.fanout mapped

/-- The selected addition program acts on a dense system. -/
@[simp] theorem denseSelectedAddSystemProgram_run
    (modulus scalar source target : ℕ)
    (system : DenseSystemWord) :
    (denseSelectedAddSystemProgram modulus).run
        (((scalar, source), target), system) =
      denseSelectedAddSystem modulus scalar source target system := by
  simp [denseSelectedAddSystemProgram, denseSelectedAddSystem]

/-- A canonical dense system stays canonical after a selected row
addition, including when a control index is out of range. -/
theorem denseSelectedAddSystem_valid
    (modulus scalar source target : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system) :
    DenseSystemValid modulus
      (denseSelectedAddSystem modulus scalar source target system) := by
  refine ⟨hvalid.1, ?_⟩
  intro row hrow
  change row ∈
    (system.2.mapIdx fun index old =>
      if index = target then
        denseAddRow modulus scalar
          (system.2[source]?.getD ([], 0)) old
      else old) at hrow
  obtain ⟨index, hindex, rfl⟩ := List.mem_mapIdx.mp hrow
  have hold := hvalid.2 system.2[index]
    (List.getElem_mem hindex)
  change (if index = target then
      denseAddRow modulus scalar
        (system.2[source]?.getD ([], 0)) system.2[index]
    else system.2[index]).1.length = system.1 ∧
      (if index = target then
        denseAddRow modulus scalar
          (system.2[source]?.getD ([], 0)) system.2[index]
      else system.2[index]).2 < modulus ∧
      ∀ coefficient ∈ (if index = target then
        denseAddRow modulus scalar
          (system.2[source]?.getD ([], 0)) system.2[index]
      else system.2[index]).1,
        coefficient < modulus
  by_cases htarget : index = target
  · subst target
    have hnew := denseAddRow_width_and_bound modulus scalar
      (system.2[source]?.getD ([], 0)) system.2[index]
      hvalid.1
    simpa using
      (⟨hnew.1.trans hold.1, hnew.2.2, hnew.2.1⟩ :
        (denseAddRow modulus scalar
          (system.2[source]?.getD ([], 0)) system.2[index]).1.length =
            system.1 ∧
          (denseAddRow modulus scalar
            (system.2[source]?.getD ([], 0)) system.2[index]).2 <
              modulus ∧
          ∀ coefficient ∈ (denseAddRow modulus scalar
            (system.2[source]?.getD ([], 0)) system.2[index]).1,
              coefficient < modulus)
  · simpa only [ite_eq_right htarget] using hold

private theorem denseSelectedAdd_equations_iff_of_pivot
    (modulus scalar source target : ℕ)
    (system : DenseSystemWord) (labels : List ℕ)
    (hvalid : DenseSystemValid modulus system)
    (hsource : source < system.2.length)
    (hpivot : denseCyclicRowValue modulus system.1
        system.2[source].1 labels =
      (system.2[source].2 : ZMod modulus)) :
    (∀ row ∈ (denseSelectedAddSystem modulus scalar
        source target system).2,
      denseCyclicRowValue modulus system.1 row.1 labels =
        (row.2 : ZMod modulus)) ↔
      ∀ row ∈ system.2,
        denseCyclicRowValue modulus system.1 row.1 labels =
          (row.2 : ZMod modulus) := by
  let pivot : List ℕ × ℕ := system.2[source]
  let transform : ℕ → (List ℕ × ℕ) → (List ℕ × ℕ) :=
    fun index row =>
      if index = target then
        denseAddRow modulus scalar pivot row else row
  simp only [denseSelectedAddSystem,
    List.getElem?_eq_getElem hsource, Option.getD_some]
  change (∀ row ∈ system.2.mapIdx transform,
      denseCyclicRowValue modulus system.1 row.1 labels =
        (row.2 : ZMod modulus)) ↔ _
  apply forall_mapIdx_iff
  intro index hindex
  by_cases htarget : index = target
  · subst target
    simp only [transform, ↓reduceIte]
    exact denseAddRow_equation_iff modulus system.1 scalar
      pivot system.2[index] labels
      (hvalid.2 system.2[index]
        (List.getElem_mem hindex)).1
      hpivot
  · simp [transform, htarget]

/-- A distinct retained source row makes the source-paid dense row
operation reversible on the complete numeric solution set. -/
theorem denseSelectedAddSystemProgram_solution_iff
    (modulus scalar source target : ℕ)
    (system : DenseSystemWord) (labels : List ℕ)
    (hvalid : DenseSystemValid modulus system)
    (hsource : source < system.2.length)
    (hdistinct : source ≠ target) :
    DenseSystemSolution modulus
        ((denseSelectedAddSystemProgram modulus).run
          (((scalar, source), target), system)) labels ↔
      DenseSystemSolution modulus system labels := by
  rw [denseSelectedAddSystemProgram_run]
  have htransvalid := denseSelectedAddSystem_valid modulus
    scalar source target system hvalid
  have hsourceTrans : source <
      (denseSelectedAddSystem modulus scalar
        source target system).2.length := by
    simpa [denseSelectedAddSystem] using hsource
  have hpivotTransformed
      (hsolution : DenseSystemSolution modulus
        (denseSelectedAddSystem modulus scalar
          source target system) labels) :
      denseCyclicRowValue modulus system.1
        system.2[source].1 labels =
          (system.2[source].2 : ZMod modulus) := by
    have hrow := hsolution.2.2.2 _
      (List.getElem_mem hsourceTrans)
    simpa [denseSelectedAddSystem, hdistinct] using hrow
  constructor
  · rintro ⟨_, hlength, hbounds, hrows⟩
    have hpivot := hpivotTransformed
      ⟨htransvalid, hlength, hbounds, hrows⟩
    exact ⟨hvalid, hlength, hbounds,
      (denseSelectedAdd_equations_iff_of_pivot modulus scalar
        source target system labels hvalid hsource hpivot).1 hrows⟩
  · rintro ⟨_, hlength, hbounds, hrows⟩
    have hpivot := hrows system.2[source]
      (List.getElem_mem hsource)
    exact ⟨htransvalid, hlength, hbounds,
      (denseSelectedAdd_equations_iff_of_pivot modulus scalar
        source target system labels hvalid hsource hpivot).2 hrows⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
