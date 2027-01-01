module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseSolution
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnForwardCosetProgramExact
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnNumericComparison
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid column addition on fixed-width cyclic systems

The scalar and both column indices are source controls. Each physical
row retains its width and right-hand side. The fixed modulus is
compiled into the standard TM2 program.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSmithDenseColumnAdd.N := natBitEncoding
open FiniteNetworkCyclicSmithDenseColumnAdd
abbrev FiniteNetworkCyclicSmithDenseColumnAdd.NL := listBitEncoding N
abbrev FiniteNetworkCyclicSmithDenseColumnAdd.Row := prodBitEncoding NL N
abbrev FiniteNetworkCyclicSmithDenseColumnAdd.Rows := listBitEncoding Row
abbrev FiniteNetworkCyclicSmithDenseColumnAdd.Control := prodBitEncoding (prodBitEncoding N N) N
abbrev FiniteNetworkCyclicSmithDenseColumnAdd.RowInput := prodBitEncoding Control Row
abbrev FiniteNetworkCyclicSmithDenseColumnAdd.RowsInput := prodBitEncoding Control Rows
noncomputable abbrev FiniteNetworkCyclicSmithDenseColumnAdd.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows
noncomputable abbrev FiniteNetworkCyclicSmithDenseColumnAdd.SystemInput :=
  prodBitEncoding Control DenseEncoding

/-- Add `scalar` times the source coefficient to the target
coefficient, using only physically present entries. -/
def denseColumnAddRow (modulus scalar source target : ℕ)
    (row : List ℕ × ℕ) : List ℕ × ℕ :=
  (columnBackwardFramedWord modulus (negatedScalar modulus scalar)
      target source row.1, row.2)

/-- Add `scalar` times the source column to the target column in every row of a dense system. -/
def denseColumnAddSystem (modulus scalar source target : ℕ)
    (system : DenseSystemWord) : DenseSystemWord :=
  (system.1, system.2.map (denseColumnAddRow modulus scalar source target))

/-- The fixed-modulus row operation reads a full framed row and
prints exactly one framed row. -/
noncomputable def denseColumnAddRowProgram (modulus : ℕ) :
    Program ((((ℕ × ℕ) × ℕ) × (List ℕ × ℕ)))
      (List ℕ × ℕ) RowInput Row := by
  let control : Program _ ((ℕ × ℕ) × ℕ) RowInput Control :=
    projectFirst Control Row
  let row : Program _ (List ℕ × ℕ) RowInput Row :=
    projectSecond Control Row
  let first : Program _ (ℕ × ℕ) RowInput
      (prodBitEncoding N N) :=
    (projectFirst (prodBitEncoding N N) N).comp control
  let scalar : Program _ ℕ RowInput N :=
    (projectFirst N N).comp first
  let source : Program _ ℕ RowInput N :=
    (projectSecond N N).comp first
  let target : Program _ ℕ RowInput N :=
    (projectSecond (prodBitEncoding N N) N).comp control
  let coefficients : Program _ (List ℕ) RowInput NL :=
    (projectFirst NL N).comp row
  let rhs : Program _ ℕ RowInput N :=
    (projectSecond NL N).comp row
  let changed : Program _ (List ℕ) RowInput NL :=
    (cyclicColumnForwardFramedWordProgram modulus).comp
      (((scalar.fanout target).fanout source).fanout coefficients)
  exact changed.fanout rhs

/-- The column addition program adds the scaled source column to the target column of a row. -/
@[simp] theorem denseColumnAddRowProgram_run
    (modulus scalar source target : ℕ) (row : List ℕ × ℕ) :
    (denseColumnAddRowProgram modulus).run
        (((scalar, source), target), row) =
      denseColumnAddRow modulus scalar source target row := by
  simp [denseColumnAddRowProgram, denseColumnAddRow]

/-- Apply the same column shear to every physically framed row. -/
noncomputable def denseColumnAddRowsProgram (modulus : ℕ) :
    Program ((((ℕ × ℕ) × ℕ) × List (List ℕ × ℕ)))
      (List (List ℕ × ℕ)) RowsInput Rows :=
  retainedWordRow (denseColumnAddRowProgram modulus)

/-- The column addition program acts on each row. -/
@[simp] theorem denseColumnAddRowsProgram_run
    (modulus scalar source target : ℕ)
    (rows : List (List ℕ × ℕ)) :
    (denseColumnAddRowsProgram modulus).run
        (((scalar, source), target), rows) =
      rows.map (denseColumnAddRow modulus scalar source target) := by
  simp [denseColumnAddRowsProgram]

/-- The unary declared width is retained by the system writer. -/
noncomputable def denseColumnAddSystemProgram (modulus : ℕ) :
    Program ((((ℕ × ℕ) × ℕ) × DenseSystemWord))
      DenseSystemWord SystemInput DenseEncoding := by
  let control : Program _ ((ℕ × ℕ) × ℕ) SystemInput Control :=
    projectFirst Control DenseEncoding
  let system : Program _ DenseSystemWord SystemInput DenseEncoding :=
    projectSecond Control DenseEncoding
  let count : Program _ ℕ SystemInput unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding Rows).comp system
  let rows : Program _ (List (List ℕ × ℕ)) SystemInput Rows :=
    (projectSecond unaryNatBitEncoding Rows).comp system
  let changed : Program _ (List (List ℕ × ℕ)) SystemInput Rows :=
    (denseColumnAddRowsProgram modulus).comp (control.fanout rows)
  exact count.fanout changed

/-- The column addition program acts on a dense system. -/
@[simp] theorem denseColumnAddSystemProgram_run
    (modulus scalar source target : ℕ) (system : DenseSystemWord) :
    (denseColumnAddSystemProgram modulus).run
        (((scalar, source), target), system) =
      denseColumnAddSystem modulus scalar source target system := by
  simp [denseColumnAddSystemProgram, denseColumnAddSystem]

/-- The coefficient and variable shears are transposes for the
finite cyclic dot product. -/
private theorem dot_columnForwardVector
    {modulus count : ℕ}
    (source target : Fin count) (scalar : ZMod modulus)
    (coefficients labels : Fin count → ZMod modulus) :
    (∑ index : Fin count,
      columnForwardVector target source scalar coefficients index *
        labels index) =
      ∑ index : Fin count,
        coefficients index *
          columnForwardVector source target scalar labels index := by
  have hleft (index : Fin count) :
      columnForwardVector target source scalar coefficients index *
          labels index =
        coefficients index * labels index +
          if index = target then
            scalar * coefficients source * labels target else 0 := by
    by_cases h : index = target
    · subst index
      simp [columnForwardVector]
      ring
    · simp [columnForwardVector, h]
  have hright (index : Fin count) :
      coefficients index *
          columnForwardVector source target scalar labels index =
        coefficients index * labels index +
          if index = source then
            scalar * coefficients source * labels target else 0 := by
    by_cases h : index = source
    · subst index
      simp [columnForwardVector]
      ring
    · simp [columnForwardVector, h]
  simp_rw [hleft, hright]
  simp [Finset.sum_add_distrib]

/-- On a canonical row of declared width, the physical printer is
the exact algebraic coefficient shear. -/
theorem denseColumnAddRow_coefficients_eq
    (modulus count scalar : ℕ) (hpositive : 0 < modulus)
    (source target : Fin count) (hdistinct : source ≠ target)
    (row : List ℕ × ℕ) (hwidth : row.1.length = count)
    (hbound : ∀ coefficient ∈ row.1, coefficient < modulus) :
    (denseColumnAddRow modulus scalar source.val target.val row).1 =
      columnForwardWord modulus count hpositive target source
        (scalar : ZMod modulus) (Ne.symm hdistinct) row.1 := by
  change columnBackwardFramedWord modulus
    (negatedScalar modulus scalar) target.val source.val row.1 = _
  have hrun := cyclicColumnForwardFramedWordProgram_run_eq modulus count
    scalar hpositive target source (Ne.symm hdistinct) row.1
    hwidth hbound
  rw [cyclicColumnForwardFramedWordProgram_run] at hrun
  exact hrun

/-- A valid dense system remains fixed-width and canonical after a
column shear. The right-hand sides are retained literally. -/
theorem denseColumnAddSystem_valid
    (modulus scalar : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (source target : Fin system.1) (hdistinct : source ≠ target) :
    DenseSystemValid modulus
      (denseColumnAddSystem modulus scalar source.val target.val system) := by
  refine ⟨hvalid.1, ?_⟩
  change ∀ changed ∈
      system.2.map (denseColumnAddRow modulus scalar source.val target.val),
      changed.1.length = system.1 ∧ changed.2 < modulus ∧
        ∀ coefficient ∈ changed.1, coefficient < modulus
  intro changed hchanged
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hchanged
  have hr := hvalid.2 row hrow
  have hprinted := denseColumnAddRow_coefficients_eq modulus system.1
    scalar hvalid.1 source target hdistinct row hr.1 hr.2.2
  refine ⟨?_, hr.2.1, ?_⟩
  · rw [hprinted]
    simp [columnForwardWord, columnBackwardWord]
  · rw [hprinted]
    exact columnBackwardWord_bound modulus system.1 hvalid.1
      target source (-(scalar : ZMod modulus))
      (Ne.symm hdistinct) row.1

/-- A canonical dense row after the printed column shear has the
same value at new labels as the old row at forward-sheared labels. -/
theorem denseCyclicRowValue_columnAddRow
    (modulus count scalar : ℕ) (hpositive : 0 < modulus)
    (source target : Fin count) (hdistinct : source ≠ target)
    (row : List ℕ × ℕ)
    (hwidth : row.1.length = count)
    (hbound : ∀ coefficient ∈ row.1, coefficient < modulus)
    (word : CanonicalLabelWord modulus count) :
    denseCyclicRowValue modulus count
        (denseColumnAddRow modulus scalar source.val target.val row).1
        word.val =
      denseCyclicRowValue modulus count row.1
        (columnForwardNumericWordEquiv modulus count hpositive source
          target (scalar : ZMod modulus) hdistinct word).val := by
  have hprinted := denseColumnAddRow_coefficients_eq modulus count
    scalar hpositive source target hdistinct row hwidth hbound
  have hcoeff :
      wordVector modulus count
          (denseColumnAddRow modulus scalar source.val target.val row).1 =
        columnForwardVector target source (scalar : ZMod modulus)
          (wordVector modulus count row.1) := by
    rw [hprinted]
    exact wordVector_columnForwardWord modulus count hpositive
      target source (scalar : ZMod modulus) (Ne.symm hdistinct) row.1
  have hlabels :
      wordVector modulus count
          (columnForwardNumericWordEquiv modulus count hpositive source
            target (scalar : ZMod modulus) hdistinct word).val =
        columnForwardVector source target (scalar : ZMod modulus)
          (wordVector modulus count word.val) := by
    funext index
    exact columnForwardNumericWordEquiv_coord hpositive source target
      (scalar : ZMod modulus) hdistinct word index
  unfold denseCyclicRowValue
  change (∑ index : Fin count,
      wordVector modulus count
          (denseColumnAddRow modulus scalar source.val target.val row).1
          index * wordVector modulus count word.val index) =
    ∑ index : Fin count,
      wordVector modulus count row.1 index *
        wordVector modulus count
          (columnForwardNumericWordEquiv modulus count hpositive source
            target (scalar : ZMod modulus) hdistinct word).val index
  rw [hcoeff, hlabels]
  exact dot_columnForwardVector source target
    (scalar : ZMod modulus) _ _

/-- The source-paid dense column shear transports canonical
solutions by the matching invertible variable shear. -/
theorem denseSystemSolution_columnAddSystem_iff
    (modulus scalar : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (source target : Fin system.1) (hdistinct : source ≠ target)
    (word : CanonicalLabelWord modulus system.1) :
    DenseSystemSolution modulus
        (denseColumnAddSystem modulus scalar source.val target.val system)
        word.val ↔
      DenseSystemSolution modulus system
        (columnForwardNumericWordEquiv modulus system.1 hvalid.1
          source target (scalar : ZMod modulus) hdistinct word).val := by
  let forward := columnForwardNumericWordEquiv modulus system.1
    hvalid.1 source target (scalar : ZMod modulus) hdistinct word
  constructor
  · rintro ⟨_, _, _, hrows⟩
    refine ⟨hvalid, forward.property.1, forward.property.2, ?_⟩
    intro row hrow
    have hchanged : denseColumnAddRow modulus scalar source.val
        target.val row ∈
        (denseColumnAddSystem modulus scalar source.val target.val
          system).2 :=
      List.mem_map.mpr ⟨row, hrow, rfl⟩
    have heq := hrows _ hchanged
    exact (denseCyclicRowValue_columnAddRow modulus system.1 scalar
      hvalid.1 source target hdistinct row
      (hvalid.2 row hrow).1 (hvalid.2 row hrow).2.2 word).symm.trans heq
  · rintro ⟨_, _, _, hrows⟩
    refine ⟨denseColumnAddSystem_valid modulus scalar system hvalid
      source target hdistinct, word.property.1, word.property.2, ?_⟩
    intro changed hchanged
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hchanged
    have heq := hrows row hrow
    exact (denseCyclicRowValue_columnAddRow modulus system.1 scalar
      hvalid.1 source target hdistinct row
      (hvalid.2 row hrow).1 (hvalid.2 row hrow).2.2 word).trans heq

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
