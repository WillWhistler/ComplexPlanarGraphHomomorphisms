module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedCyclicCosetPhaseTriples
public import SymPlGH.Bridge.Presented.PresentedQuadraticSmithNumericPolarSound
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Guarded numeric Gram of a generic fixed-cyclic quadratic source

The generic Smith field table is searched against a fixed root-power
catalog. Every cell must match before a numeric Gram is returned.
This is a physical standard-TM2 guard, so a source with a field
polarization outside the catalog produces an explicit inner `none`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open FiniteNetworkCyclicSmith

abbrev N_presentedQuadraticFixedCyclicNumericGramSource := natBitEncoding
abbrev NL_presentedQuadraticFixedCyclicNumericGramSource := listBitEncoding N_presentedQuadraticFixedCyclicNumericGramSource
abbrev NLL_presentedQuadraticFixedCyclicNumericGramSource := listBitEncoding NL_presentedQuadraticFixedCyclicNumericGramSource
noncomputable abbrev FieldRows_presentedQuadraticFixedCyclicNumericGramSource {d : ℕ} (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev FieldRow_presentedQuadraticFixedCyclicNumericGramSource {d : ℕ} (P : Presentation d) :=
  listBitEncoding P.bitEncoding
noncomputable abbrev PresentedQuadraticFixedCyclicNumericGramSource.Table {d : ℕ} (P : Presentation d) :=
  prodBitEncoding (FieldRow_presentedQuadraticFixedCyclicNumericGramSource P) (FieldRows_presentedQuadraticFixedCyclicNumericGramSource P)
open PresentedQuadraticFixedCyclicNumericGramSource
noncomputable abbrev PresentedQuadraticFixedCyclicNumericGramSource.CosetTable {d : ℕ} (P : Presentation d) :=
  prodBitEncoding cosetEncoding (Table P)

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K]
  (modulus : ℕ) (root : P.K)

/-- Compute and guard the numeric root-power Gram for a Smith coset
and the ambient fixed-field phase table. -/
noncomputable def fixedCyclicCosetNumericGramProgram :
    Program (CosetWord × (List P.K × List (List P.K)))
      (Option (List (List ℕ)))
      (CosetTable P) (optionBitEncoding NLL_presentedQuadraticFixedCyclicNumericGramSource) := by
  let field := fixedCyclicCosetFieldPhaseTableProgram P modulus
  let polar : Program _ (List (List P.K)) (CosetTable P)
      (FieldRows_presentedQuadraticFixedCyclicNumericGramSource P) :=
    (projectFirst (FieldRows_presentedQuadraticFixedCyclicNumericGramSource P) (FieldRow_presentedQuadraticFixedCyclicNumericGramSource P)).comp field
  exact (quadraticAcceptPolarRootRowsProgram modulus).comp
    ((P.quadraticPolarRootRowsProgram modulus root).comp polar)

/-- The numeric Gram program computes the Gram rows of a coset. -/
@[simp] theorem fixedCyclicCosetNumericGramProgram_run
    (coset : CosetWord)
    (field : List P.K × List (List P.K)) :
    (fixedCyclicCosetNumericGramProgram P modulus root).run
      (coset, field) =
      (quadraticAcceptPolarRootRowsProgram modulus).run
        ((P.quadraticPolarRootRowsProgram modulus root).run
          ((fixedCyclicCosetFieldPhaseTableProgram P modulus).run
            (coset, field)).1) := by
  rfl

/-- Accepted numbers have exactly the Smith-generator square shape,
canonical residues, and the original fixed-field root powers. -/
theorem fixedCyclicCosetNumericGramProgram_some_exact
    (hpositive : 0 < modulus)
    (coset : CosetWord)
    (sourceField : List P.K × List (List P.K))
    (numeric : List (List ℕ))
    (haccept : (fixedCyclicCosetNumericGramProgram
      P modulus root).run (coset, sourceField) =
        some numeric) :
    numeric.length = coset.2.2.length ∧
      (∀ row ∈ numeric,
        row.length = coset.2.2.length ∧
          ∀ value ∈ row, value < modulus) ∧
      ∀ first second : Fin coset.2.2.length,
        root ^ ((numeric[first.val]?.getD [])[second.val]?.getD 0) =
          (((fixedCyclicCosetFieldPhaseTableProgram P modulus).run
            (coset, sourceField)).1[first.val]?.getD
              [])[second.val]?.getD 0 := by
  let field := (fixedCyclicCosetFieldPhaseTableProgram
    P modulus).run (coset, sourceField)
  have hshape : field.1.length = coset.2.2.length ∧
      (∀ row ∈ field.1,
        row.length = coset.2.2.length) ∧
      field.2.length = coset.2.2.length :=
    fixedCyclicCosetFieldPhaseTableProgram_shape
      P modulus coset sourceField
  let tags := (P.quadraticPolarRootRowsProgram
    modulus root).run field.1
  have htagsLength : tags.length = coset.2.2.length := by
    simpa only [tags, P.quadraticPolarRootRowsProgram_run,
      List.length_map]
      using hshape.1
  have htagsRows : ∀ row ∈ tags,
      row.length = coset.2.2.length := by
    intro row hrow
    rw [show tags = field.1.map
        (fun sourceRow => sourceRow.map
          (P.quadraticPolarRootIndexProgram modulus root).run) by
          rfl] at hrow
    obtain ⟨sourceRow, hsource, rfl⟩ := List.mem_map.mp hrow
    simpa using hshape.2.1 sourceRow hsource
  have haccepted :
      (quadraticAcceptPolarRootRowsProgram modulus).run tags =
        some numeric := by
    simpa only [fixedCyclicCosetNumericGramProgram_run]
      using haccept
  obtain ⟨hnumericLength, hnumericRows⟩ :=
    quadraticAcceptPolarRootRowsProgram_some_square
      modulus coset.2.2.length hpositive tags
      htagsLength htagsRows numeric haccepted
  refine ⟨hnumericLength, hnumericRows, ?_⟩
  intro first second
  have hfirst : first.val < field.1.length := by
    rw [hshape.1]
    exact first.isLt
  have hsecond : second.val < field.1[first.val].length := by
    rw [hshape.2.1 field.1[first.val]
      (List.getElem_mem hfirst)]
    exact second.isLt
  exact P.quadraticPolarRootRows_accept_some_entry
    modulus root field.1 numeric haccepted
    first.val second.val hfirst hsecond

/-- The generic network's physical source program distinguishes
infeasible affine support from a feasible coset whose polarization
cannot be indexed by the chosen fixed root. -/
noncomputable def fixedCyclicQuadraticSmithNumericGramProgram
    (hpositive : 0 < modulus) :
    Program (FixedCyclicQuadraticNetworkWord P)
      (Option (CosetWord × Option (List (List ℕ))))
      (fixedCyclicQuadraticNetworkEncoding P)
      (optionBitEncoding
        (prodBitEncoding cosetEncoding
          (optionBitEncoding NLL_presentedQuadraticFixedCyclicNumericGramSource))) := by
  let I := fixedCyclicQuadraticNetworkEncoding P
  let metadata : Program _
      (P.K × (List P.K × List (List P.K))) I
      (prodBitEncoding P.bitEncoding (Table P)) :=
    projectSecond sizedSystemEncoding
      (prodBitEncoding P.bitEncoding (Table P))
  let field : Program _ (List P.K × List (List P.K))
      I (Table P) :=
    (projectSecond P.bitEncoding (Table P)).comp metadata
  let support :=
    fixedCyclicQuadraticSupportProgram P modulus hpositive
  exact
    (mapOptionWithRetained
      (fixedCyclicCosetNumericGramProgram P modulus root)
      (0, ([], []))).comp (support.fanout field)

/-- The numeric Gram program computes the guarded numeric Gram rows of a fixed-cyclic quadratic
    source. -/
@[simp] theorem fixedCyclicQuadraticSmithNumericGramProgram_run
    (hpositive : 0 < modulus)
    (input : FixedCyclicQuadraticNetworkWord P) :
    (fixedCyclicQuadraticSmithNumericGramProgram P modulus
      root hpositive).run input =
      ((cyclicSizedAllPositiveSolver modulus hpositive).solve.run
        input.1).map fun coset =>
          (coset,
            (fixedCyclicCosetNumericGramProgram
              P modulus root).run (coset, input.2.2)) := by
  rcases input with ⟨system, ⟨scalar, field⟩⟩
  simp [fixedCyclicQuadraticSmithNumericGramProgram]

/-- An accepted source packet has exact affine support and an
entrywise sound, canonical root-power Gram square. -/
theorem fixedCyclicQuadraticSmithNumericGramProgram_accepted_exact
    (hpositive : 0 < modulus)
    (input : FixedCyclicQuadraticNetworkWord P)
    (coset : CosetWord)
    (numeric : List (List ℕ))
    (hrun : (fixedCyclicQuadraticSmithNumericGramProgram
      P modulus root hpositive).run input =
        some (coset, some numeric)) :
    coset.1 = input.1.1 ∧
      CosetValid modulus coset ∧
      (∀ labels : List ℕ,
        CosetContains modulus coset labels ↔
          SystemSolution modulus input.1 labels) ∧
      numeric.length = coset.2.2.length ∧
      (∀ row ∈ numeric,
        row.length = coset.2.2.length ∧
          ∀ value ∈ row, value < modulus) ∧
      ∀ first second : Fin coset.2.2.length,
        root ^ ((numeric[first.val]?.getD [])[second.val]?.getD 0) =
          (((fixedCyclicCosetFieldPhaseTableProgram P modulus).run
            (coset, input.2.2)).1[first.val]?.getD
              [])[second.val]?.getD 0 := by
  rw [fixedCyclicQuadraticSmithNumericGramProgram_run] at hrun
  cases hsolver : (cyclicSizedAllPositiveSolver modulus
      hpositive).solve.run input.1 with
  | none => simp [hsolver] at hrun
  | some printed =>
      simp only [hsolver, Option.map_some, Option.some.injEq]
        at hrun
      have hcoset : printed = coset := congrArg Prod.fst hrun
      have hnumeric :
          (fixedCyclicCosetNumericGramProgram P modulus root).run
            (printed, input.2.2) = some numeric :=
        congrArg Prod.snd hrun
      subst coset
      have hsupport :
          (fixedCyclicQuadraticSupportProgram P modulus
            hpositive).run input = some printed := by
        simpa only [fixedCyclicQuadraticSupportProgram_run]
          using hsolver
      obtain ⟨hwidth, hvalid, hsemantic⟩ :=
        fixedCyclicQuadraticSupportProgram_some_exact
          P modulus hpositive input printed hsupport
      obtain ⟨hrows, hentries, hpower⟩ :=
        fixedCyclicCosetNumericGramProgram_some_exact
          P modulus root hpositive printed input.2.2
            numeric hnumeric
      exact ⟨hwidth, hvalid, hsemantic,
        hrows, hentries, hpower⟩

end SymPlGH.Bridge
