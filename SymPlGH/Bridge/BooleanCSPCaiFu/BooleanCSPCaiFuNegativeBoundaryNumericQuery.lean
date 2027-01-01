module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryCopyValue
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryActualSubstitution
public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPHardness
public import SymPlGH.Problem.Nonplanar.NonplanarCSPTableScale

/-!
# Source-paid numeric substitution from an all-negative copy gadget

A fixed physical gadget gives one fixed open-CSP witness over the
original right language. Its copied constraint rows are printed by
the standard-TM2 program. This file pays for the projective
scalar at every source occurrence. The planar certificate for the
printed incidence code is a separate geometric obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Reduction.Exact
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

/-- A fixed scale appears once at every source constraint, including
when some source variables are isolated or repeated in a scope. -/
theorem fixedTableCSP_value_scaled
    {F : Type*} [Field F] {d arity : ℕ}
    (I : FixedTableCSP d arity)
    (table : (Fin arity → Fin d) → F) (scalar : F) :
    I.value (fun bits => scalar * table bits) =
      scalar ^ Fintype.card I.Constraint * I.value table := by
  classical
  unfold FixedTableCSP.value
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  simp only [Finset.prod_mul_distrib]
  simp

/-- The physical numeric writer's output is the source one-table CSP
value multiplied by one scalar per source occurrence. -/
theorem openCSPSubstitutionCheckedCode_scaled_value
    (P : Presentation 2)
    (L : WeightedLanguage P.K 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (W : OpenCSPWitness L 3)
    (scalar : P.K)
    (hW : ∀ bits, W.value bits = scalar * table bits)
    (source : RawInstance.CheckedInstance (fixedTableFamily 3)) :
    checkedRawCSPPartition L
        (openCSPSubstitutionCheckedCode source W) =
      scalar ^ source.val.constraints.length *
        fixedTableCheckedPartition table source := by
  change
    ((openCSPSubstitutionCheckedCode source W).val.denoteWeighted
      L (openCSPSubstitutionCheckedCode source W).property).partitionFunction =
      scalar ^ source.val.constraints.length *
        (RawInstance.fixedTableCSP (d := 2) source).value table
  rw [openCSPSubstitutionCheckedCode_value source W]
  have htable : W.value = fun bits => scalar * table bits := by
    funext bits
    exact hW bits
  rw [htable, fixedTableCSP_value_scaled]
  change scalar ^ Fintype.card (Fin source.val.constraints.length) *
      (RawInstance.fixedTableCSP (d := 2) source).value table =
    scalar ^ source.val.constraints.length *
      (RawInstance.fixedTableCSP (d := 2) source).value table
  rw [Fintype.card_fin]

/-- The physical witness writer, viewed with the fixed-table
language's checked encoding, prints exactly the same numeric code. -/
noncomputable def openCSPSubstitutionFixedLanguageProgram
    (P : Presentation 2)
    (L : WeightedLanguage P.K 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (W : OpenCSPWitness L 3) :
    Program (CheckedRawCSP (fixedTableLanguage table))
      (CheckedRawCSP L)
      (checkedRawCSPBitEncoding (fixedTableLanguage table))
      (checkedRawCSPBitEncoding L) := by
  have hpoly : PolytimeComputable
      (checkedRawCSPBitEncoding (fixedTableLanguage table))
      (checkedRawCSPBitEncoding L)
      (fun source : CheckedRawCSP (fixedTableLanguage table) =>
        openCSPSubstitutionCheckedCode source W) := by
    have hrun :
        (openCSPSubstitutionQueryProgram W).run =
          (fun source => openCSPSubstitutionCheckedCode source W) := by
      funext source
      exact openCSPSubstitutionQueryProgram_run W source
    have hbase := (openCSPSubstitutionQueryProgram W).polytime
    rw [hrun] at hbase
    simpa [CheckedRawCSP, fixedTableLanguage_family,
      checkedRawCSPBitEncoding_eq_checkedComplexity] using hbase
  exact Program.ofPolytime _ _ _ hpoly

@[simp] theorem openCSPSubstitutionFixedLanguageProgram_run
    (P : Presentation 2)
    (L : WeightedLanguage P.K 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (W : OpenCSPWitness L 3)
    (source : CheckedRawCSP (fixedTableLanguage table)) :
    (openCSPSubstitutionFixedLanguageProgram P L table W).run source =
      openCSPSubstitutionCheckedCode source W := rfl

/-- One standard-TM2 numeric query replaces a scaled generated
ternary by the original fixed right language. The recovery program
computes its inverse scalar power from the encoded source row count. -/
noncomputable def openCSPSubstitutionScaledStructuredFiniteQuery
    (P : Presentation 2)
    (L : WeightedLanguage P.K 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (W : OpenCSPWitness L 3)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (hW : ∀ bits, W.value bits = scalar * table bits) :
    StructuredFiniteQuery
      (checkedRawCSPBitEncoding (fixedTableLanguage table))
      (checkedRawCSPBitEncoding L)
      P.bitEncoding P.bitEncoding
      (fixedTableCheckedPartition table)
      (checkedRawCSPPartition L) :=
  ({ transformProgram :=
       openCSPSubstitutionFixedLanguageProgram P L table W
     recoverProgram :=
       scaleCheckedCSPAnswerProgram P
         (fixedTableLanguage table) scalar⁻¹
     correct := fun source => by
       rw [scaleCheckedCSPAnswerProgram_run]
       rw [openCSPSubstitutionFixedLanguageProgram_run]
       rw [openCSPSubstitutionCheckedCode_scaled_value
         P L table W scalar hW source]
       simp [hscalar] } :
    ProgramRecovery
      (checkedRawCSPBitEncoding (fixedTableLanguage table))
      (checkedRawCSPBitEncoding L)
      P.bitEncoding P.bitEncoding
      (fixedTableCheckedPartition table)
      (checkedRawCSPPartition L)).toStructuredFiniteQuery 0

/-- The scaled substitution reduction makes the single query of the substituted source. -/
@[simp] theorem openCSPSubstitutionScaledStructuredFiniteQuery_queries
    (P : Presentation 2)
    (L : WeightedLanguage P.K 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (W : OpenCSPWitness L 3)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (hW : ∀ bits, W.value bits = scalar * table bits)
    (source : CheckedRawCSP (fixedTableLanguage table)) :
    (openCSPSubstitutionScaledStructuredFiniteQuery
      P L table W scalar hscalar hW).queries source =
      [openCSPSubstitutionCheckedCode source W] := rfl

/-- An actual all-negative gadget over direct-copy left rows gives
the fixed witness and its exact scale law to the numeric compiler. -/
noncomputable def caiFuNegativeBoundaryNumericStructuredFiniteQuery
    (P : Presentation 2) (maxArity : ℕ)
    (table : (Fin 3 → Fin 2) → P.K)
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right maxArity)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ bits,
      actual.sourceValue bits = scalar * table bits) :
    StructuredFiniteQuery
      (checkedRawCSPBitEncoding (fixedTableLanguage table))
      (checkedRawCSPBitEncoding (languageOfList P.palette.right))
      P.bitEncoding P.bitEncoding
      (fixedTableCheckedPartition table)
      (checkedRawCSPPartition (languageOfList P.palette.right)) :=
  openCSPSubstitutionScaledStructuredFiniteQuery P
    (languageOfList P.palette.right) table actual.toOpenCSPWitness
    scalar hscalar (by
      intro bits
      simpa only [caiFuBoundedCopyPalette] using
        (actual.toOpenCSPWitness_value_eq_sourceValue bits).trans
          (htable bits))

/-- The negative boundary reduction makes a single query. -/
@[simp] theorem caiFuNegativeBoundaryNumericStructuredFiniteQuery_queries
    (P : Presentation 2) (maxArity : ℕ)
    (table : (Fin 3 → Fin 2) → P.K)
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right maxArity)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ bits,
      actual.sourceValue bits = scalar * table bits)
    (source : CheckedRawCSP (fixedTableLanguage table)) :
    (caiFuNegativeBoundaryNumericStructuredFiniteQuery
      P maxArity table actual scalar hscalar htable).queries source =
      [openCSPSubstitutionCheckedCode source
        actual.toOpenCSPWitness] := rfl

end SymPlGH.Bridge
