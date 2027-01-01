module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffinePhaseCanonicalPacket
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Fixed local affine-phase coefficient tables

For one fixed Boolean language, every local scalar, basis-vector
phase and basis-pair polar value is a program constant. Numeric
language labels and physical port indices select those constants in
standard TM2 time. The port matrices include diagonal entries;
repeated source variables are handled by later aggregation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)
    {ι : P.K} (tables : FixedLanguageAffinePhaseTables P language ι)

abbrev N_booleanCSPAffinePhaseFixedLookup := natBitEncoding
abbrev BooleanCSPAffinePhaseFixedLookup.F4 := finBitEncoding 4
open BooleanCSPAffinePhaseFixedLookup
abbrev B_booleanCSPAffinePhaseFixedLookup := boolBitEncoding

/-- Scalar constants in fixed language-label order. -/
noncomputable def FixedLanguageAffinePhaseTables.scalarRow : List P.K :=
  List.ofFn tables.scalar

/-- Phase of every local coordinate basis vector in label/port order. -/
noncomputable def FixedLanguageAffinePhaseTables.unaryPhaseRows :
    List (List (Fin 4)) :=
  List.ofFn fun label : Fin language.signatureCount =>
    List.ofFn fun port : Fin (language.arity label) =>
      phaseFin4
        (tables.phase label
          (affineCanonicalBasis (language.arity label) port))

/-- Boolean polar entries on every ordered pair of local basis
vectors, including diagonal pairs. -/
noncomputable def FixedLanguageAffinePhaseTables.polarRows :
    List (List (List Bool)) :=
  List.ofFn fun label : Fin language.signatureCount =>
    List.ofFn fun first : Fin (language.arity label) =>
      List.ofFn fun second : Fin (language.arity label) =>
        boolOfF2
          (tables.polar label
            (affineCanonicalBasis (language.arity label) first)
            (affineCanonicalBasis (language.arity label) second))

/-- Numeric lookup of a fixed constraint scalar. -/
noncomputable def fixedAffineScalarLookupProgram :
    Program ℕ P.K N_booleanCSPAffinePhaseFixedLookup P.bitEncoding :=
  (selectFramedListGetD P.bitEncoding 1).comp
    ((Program.identity N_booleanCSPAffinePhaseFixedLookup).fanout
      (constant N_booleanCSPAffinePhaseFixedLookup (listBitEncoding P.bitEncoding)
        (tables.scalarRow P language)))

/-- The scalar lookup program reads the scalar of a label, with default one. -/
@[simp] theorem fixedAffineScalarLookupProgram_run (label : ℕ) :
    (fixedAffineScalarLookupProgram P language tables).run label =
      (tables.scalarRow P language).getD label 1 := rfl

/-- The scalar lookup program returns the scalar of each signature label. -/
theorem fixedAffineScalarLookupProgram_valid
    (label : Fin language.signatureCount) :
    (fixedAffineScalarLookupProgram P language tables).run label.val =
      tables.scalar label := by
  simp [FixedLanguageAffinePhaseTables.scalarRow]

/-- Numeric lookup of one local coordinate phase. -/
noncomputable def fixedAffineUnaryPhaseLookupProgram :
    Program (ℕ × ℕ) (Fin 4)
      (prodBitEncoding N_booleanCSPAffinePhaseFixedLookup N_booleanCSPAffinePhaseFixedLookup) F4 := by
  let source := prodBitEncoding N_booleanCSPAffinePhaseFixedLookup N_booleanCSPAffinePhaseFixedLookup
  let label := projectFirst N_booleanCSPAffinePhaseFixedLookup N_booleanCSPAffinePhaseFixedLookup
  let port := projectSecond N_booleanCSPAffinePhaseFixedLookup N_booleanCSPAffinePhaseFixedLookup
  let rows := constant source
    (listBitEncoding (listBitEncoding F4))
      (tables.unaryPhaseRows P language)
  let row := (selectFramedListGetD (listBitEncoding F4) []).comp
    (label.fanout rows)
  exact (selectFramedListGetD F4 0).comp (port.fanout row)

/-- The unary phase lookup program reads the phase of a label at a port, with default zero. -/
@[simp] theorem fixedAffineUnaryPhaseLookupProgram_run
    (label port : ℕ) :
    (fixedAffineUnaryPhaseLookupProgram P language tables).run
      (label, port) =
      (((tables.unaryPhaseRows P language).getD label []).getD
        port 0) := rfl

/-- The unary phase lookup program returns the unary phase of each port. -/
theorem fixedAffineUnaryPhaseLookupProgram_valid
    (label : Fin language.signatureCount)
    (port : Fin (language.arity label)) :
    (fixedAffineUnaryPhaseLookupProgram P language tables).run
      (label.val, port.val) =
      phaseFin4 (tables.phase label
        (affineCanonicalBasis (language.arity label) port)) := by
  simp [FixedLanguageAffinePhaseTables.unaryPhaseRows]

/-- Numeric lookup of one local ordered polar coefficient. -/
noncomputable def fixedAffinePolarLookupProgram :
    Program (ℕ × (ℕ × ℕ)) Bool
      (prodBitEncoding N_booleanCSPAffinePhaseFixedLookup (prodBitEncoding N_booleanCSPAffinePhaseFixedLookup N_booleanCSPAffinePhaseFixedLookup)) B_booleanCSPAffinePhaseFixedLookup := by
  let source := prodBitEncoding N_booleanCSPAffinePhaseFixedLookup (prodBitEncoding N_booleanCSPAffinePhaseFixedLookup N_booleanCSPAffinePhaseFixedLookup)
  let label := projectFirst N_booleanCSPAffinePhaseFixedLookup (prodBitEncoding N_booleanCSPAffinePhaseFixedLookup N_booleanCSPAffinePhaseFixedLookup)
  let ports := projectSecond N_booleanCSPAffinePhaseFixedLookup (prodBitEncoding N_booleanCSPAffinePhaseFixedLookup N_booleanCSPAffinePhaseFixedLookup)
  let first := (projectFirst N_booleanCSPAffinePhaseFixedLookup N_booleanCSPAffinePhaseFixedLookup).comp ports
  let second := (projectSecond N_booleanCSPAffinePhaseFixedLookup N_booleanCSPAffinePhaseFixedLookup).comp ports
  let rows := constant source
    (listBitEncoding (listBitEncoding (listBitEncoding B_booleanCSPAffinePhaseFixedLookup)))
      (tables.polarRows P language)
  let matrix :=
    (selectFramedListGetD
      (listBitEncoding (listBitEncoding B_booleanCSPAffinePhaseFixedLookup)) []).comp
        (label.fanout rows)
  let row := (selectFramedListGetD (listBitEncoding B_booleanCSPAffinePhaseFixedLookup) []).comp
    (first.fanout matrix)
  exact (selectFramedListGetD B_booleanCSPAffinePhaseFixedLookup false).comp (second.fanout row)

/-- The polar lookup program reads the polar table at a label and a pair of ports. -/
@[simp] theorem fixedAffinePolarLookupProgram_run
    (label first second : ℕ) :
    (fixedAffinePolarLookupProgram P language tables).run
      (label, (first, second)) =
      ((((tables.polarRows P language).getD label []).getD
        first []).getD second false) := rfl

/-- The polar lookup program returns the polar coefficient of each pair of ports. -/
theorem fixedAffinePolarLookupProgram_valid
    (label : Fin language.signatureCount)
    (first second : Fin (language.arity label)) :
    (fixedAffinePolarLookupProgram P language tables).run
      (label.val, (first.val, second.val)) =
      boolOfF2
        (tables.polar label
          (affineCanonicalBasis (language.arity label) first)
          (affineCanonicalBasis (language.arity label) second)) := by
  simp [FixedLanguageAffinePhaseTables.polarRows]

end SymPlGH.Bridge
