module

public import SymPlGH.Problem.CSPMalTsevPaletteAdapterProgram
public import SymPlGH.Problem.CSPMalTsevSupport

/-!
# Correctness of the public CSP palette adapter

A fixed finite table is supplied for each language label. The adapter
groups source occurrences by that label and retains their ordered
scopes. Validity of the public instance gives the exact arity and
variable-bound facts required by the frame construction; the table
certificates give the preservation facts.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Complexity.Structured

variable {d : ℕ} {K : Type*} [Field K]

/-- The fixed tables have exact semantic support and a common
Mal'tsev polymorphism. They are constants of the fixed-language
program, rather than variable-length instance witnesses. -/
structure MalTsevPaletteTables
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d) where
  table :
    (label : Fin L.signatureCount) →
      List (List (Fin d))
  correct :
    ∀ label tuple,
      List.ofFn tuple ∈ table label ↔
        L.signature label tuple ≠ 0
  preserves :
    ∀ label,
      SymPlGH.PreservesRelation operation
        (fun tuple : Fin (L.arity label) → Fin d =>
          List.ofFn tuple ∈ table label)

/-- The support blocks of the constraints satisfy the Mal'tsev palette block specification. -/
theorem rawConstraintSupportBlocks_spec
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (default : Fin d) :
    MalTsevPaletteBlocksSpec code.variableCount default
      operation (List.ofFn L.arity)
      (rawConstraintSupportBlocks 0
        (List.ofFn tables.table) code.constraints) := by
  constructor
  · simp [rawConstraintSupportBlocks_length]
  · intro pair hpair entry hentry
    rw [rawConstraintSupportBlocks_ofFn,
      zip_ofFn_pair] at hpair
    obtain ⟨label, rfl⟩ := List.mem_ofFn.mp hpair
    obtain ⟨item, hfiltered, heq⟩ :=
      List.mem_map.mp hentry
    obtain ⟨hmem, hlabelDecide⟩ :=
      List.mem_filter.mp hfiltered
    have hlabel : item.label = label.val := by
      simpa using
        (of_decide_eq_true hlabelDecide)
    have hlocal := hwell.constraintWellFormed
      item hmem
    have hlabelFin :
        (⟨item.label, hlocal.label_lt⟩ :
          Fin L.signatureCount) = label :=
      Fin.ext hlabel
    have hscope :
        item.scope.length = L.arity label := by
      simpa [hlabelFin] using hlocal.scopeLength
    simpa only [← heq] using
      (show item.scope.length = L.arity label ∧
        (∀ index ∈ item.scope,
          index < code.variableCount) ∧
        SymPlGH.PreservesRelation operation
          (fun key : Fin (L.arity label) → Fin d =>
            List.ofFn key ∈ tables.table label)
      from ⟨hscope, hlocal.variables_lt,
        tables.preserves label⟩)

/-- The table lookup of one stored occurrence reads precisely its
native CSP local assignment. Repeated indices are handled by the
same index map on both sides; for arity zero this is the empty map. -/
theorem RawInstance.paletteEntrySatisfied_iff_local
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (default : Fin d)
    (assignment : Fin code.variableCount → Fin d)
    (constraint : Fin code.constraints.length) :
    MalTsevConstraintSatisfied default
      ((code.constraintAt constraint).scope,
        tables.table (code.labelAt hwell constraint))
      assignment ↔
        (code.denoteWeighted L hwell).signature constraint
          ((code.denoteWeighted L hwell).localAssignment
            assignment constraint) ≠ 0 := by
  let item := code.constraintAt constraint
  let label := code.labelAt hwell constraint
  have hlocal := code.constraint_at_well_formed hwell constraint
  have hkey :=
    malTsevProjectedKey_eq_reindex default
      item.scope hlocal.scopeLength
      hlocal.variables_lt assignment
  have hindex :
      malTsevConstraintIndexMap item.scope
        hlocal.scopeLength hlocal.variables_lt =
      code.variableAt hwell constraint := by
    funext port
    apply Fin.ext
    rfl
  change malTsevProjectedKey default item.scope
      (List.ofFn assignment) ∈ tables.table label ↔
    L.signature label
      (fun port => assignment
        (code.variableAt hwell constraint port)) ≠ 0
  rw [hkey, hindex]
  exact tables.correct label _

/-- The adapter's complete grouped conjunction is exactly the
nonzero-support predicate of the original checked CSP code. -/
theorem RawInstance.paletteConjunction_iff_support
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (code : RawInstance)
    (hwell : code.WellFormed L.toIndexedArityFamily)
    (default : Fin d)
    (assignment : Fin code.variableCount → Fin d) :
    MalTsevPaletteConjunction default
        (fun _ : Fin code.variableCount → Fin d => True)
        (rawConstraintSupportBlocks 0
          (List.ofFn tables.table) code.constraints)
        assignment ↔
      (code.denoteWeighted L hwell).assignmentWeight
        assignment ≠ 0 := by
  constructor
  · intro h
    apply ((code.denoteWeighted L hwell).assignmentWeight_ne_zero_iff
      assignment).mpr
    intro constraint
    let item := code.constraintAt constraint
    let label := code.labelAt hwell constraint
    have hblock :
        (code.constraints.filter (fun candidate =>
          decide (candidate.label = label.val))).map
            (fun candidate =>
              (candidate.scope, tables.table label)) ∈
        rawConstraintSupportBlocks 0
          (List.ofFn tables.table) code.constraints := by
      rw [rawConstraintSupportBlocks_ofFn]
      exact List.mem_ofFn.mpr ⟨label, by simp⟩
    have hentry :
        (item.scope, tables.table label) ∈
          (code.constraints.filter (fun candidate =>
            decide (candidate.label = label.val))).map
              (fun candidate =>
                (candidate.scope, tables.table label)) := by
      apply List.mem_map.mpr
      refine ⟨item, ?_, rfl⟩
      apply List.mem_filter.mpr
      refine ⟨code.constraintAt_mem constraint, ?_⟩
      simp [item, label, RawInstance.labelAt]
    exact
      (code.paletteEntrySatisfied_iff_local L
        operation tables hwell default assignment
        constraint).mp
        (h.2 _ hblock _ hentry)
  · intro h
    have hlocalAll :=
      ((code.denoteWeighted L hwell).assignmentWeight_ne_zero_iff
        assignment).mp h
    refine ⟨trivial, ?_⟩
    intro block hblock entry hentry
    rw [rawConstraintSupportBlocks_ofFn] at hblock
    obtain ⟨label, rfl⟩ :=
      List.mem_ofFn.mp hblock
    obtain ⟨item, hfiltered, heq⟩ :=
      List.mem_map.mp hentry
    obtain ⟨hmem, hlabelDecide⟩ :=
      List.mem_filter.mp hfiltered
    obtain ⟨constraint, hconstraint⟩ :=
      List.mem_iff_get.mp hmem
    have hitem : code.constraintAt constraint = item := by
      simpa [RawInstance.constraintAt,
        SymPlGH.Encoding.Table.entry] using
          hconstraint
    have hlabel : item.label = label.val := by
      simpa using
        (of_decide_eq_true hlabelDecide)
    have hlabelFin :
        code.labelAt hwell constraint = label := by
      apply Fin.ext
      simpa [RawInstance.labelAt, hitem]
        using hlabel
    have hlocal :=
      (code.paletteEntrySatisfied_iff_local L
        operation tables hwell default assignment
        constraint).mpr (hlocalAll constraint)
    rw [← heq]
    simpa only [hitem, hlabelFin] using hlocal

end SymPlGH.Problem.CSP
