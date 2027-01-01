module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedNumericQuery
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSource

/-!
# Planar lifting interface for mixed Cai–Fu substitution

The fixed open-CSP witness already gives a costed numeric rewrite of
every mixed `F ∪ {g}` instance and an exact scalar law. To use this
rewrite on the public encoded planar source, its rewritten numeric
code needs a complete planar `RawCode` printed by one standard-TM2
program. The printer certificate below is the precise remaining
physical row and edge obligation. Given it, this module builds the
one-query reduction between the fixed full-incidence source types.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev CaiFuMixedSourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding

/-- Erase only the encoded incidence code, retaining the certified
mixed fixed-language numeric CSP. -/
noncomputable def caiFuMixedPlanarSourceCheckedProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table))
      (CheckedRawCSP (caiFuCor76MixedLanguage P table))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table))
      (checkedRawCSPBitEncoding
        (caiFuCor76MixedLanguage P table)) := by
  let source := (Program.identity CaiFuMixedSourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P
      (caiFuCor76MixedLanguage P table))
  let raw := (projectFirst RawInstance.complexityBitEncoding
    rawCodeBitEncoding).comp source
  exact raw.certifyOutput (by
    intro input
    exact input.property.wellFormed)

/-- The checked mixed planar source program returns the source's underlying raw word. -/
@[simp] theorem caiFuMixedPlanarSourceCheckedProgram_run_val
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input).val =
      input.val.1 := rfl

/-- A single costed physical printer for the complete target
incidence map. Its certificate refers to the *exact* numeric code
printed by the mixed open-CSP writer. -/
structure CaiFuMixedPlanarPrinter
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (W : OpenCSPWitness (languageOfList P.palette.right) 3) where
  codeProgram :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table)) RawCode
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table)) rawCodeBitEncoding
  valid : ∀ input,
    RawPlanarIncidenceValid P (languageOfList P.palette.right)
      ((caiFuMixedRawCheckedCode P table
        ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
        W).val, codeProgram.run input)

/-- Pair the paid mixed numeric writer with the supplied physical
printer and attach its full-incidence planar certificate. -/
noncomputable def caiFuMixedPlanarSourceProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (W : OpenCSPWitness (languageOfList P.palette.right) 3)
    (printer : CaiFuMixedPlanarPrinter P table W) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table))
      (FixedLanguageRawPlanarIncidenceSource P
        (languageOfList P.palette.right))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right)) := by
  let checked := (caiFuMixedFixedLanguageProgram P table W).comp
    (caiFuMixedPlanarSourceCheckedProgram P table)
  let raw := (Program.eraseSubtype RawInstance.complexityBitEncoding
    (fun code => code.WellFormed
      (languageOfList P.palette.right).toIndexedArityFamily)).comp
      checked
  exact (raw.fanout printer.codeProgram).certifyOutput (by
    intro input
    exact printer.valid input)

/-- The mixed planar source program writes the checked raw code with its planar geometry. -/
@[simp] theorem caiFuMixedPlanarSourceProgram_run_val
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (W : OpenCSPWitness (languageOfList P.palette.right) 3)
    (printer : CaiFuMixedPlanarPrinter P table W)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    ((caiFuMixedPlanarSourceProgram P table W printer).run input).val =
      ((caiFuMixedRawCheckedCode P table
        ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
        W).val, printer.codeProgram.run input) := by
  rfl

/-- The physical query has exactly the numeric mixed substitution's
scaled partition value; the incidence word contributes no weight. -/
theorem caiFuMixedPlanarSourceProgram_value_scaled
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (W : OpenCSPWitness (languageOfList P.palette.right) 3)
    (scalar : P.K)
    (hW : ∀ bits, W.value bits = scalar * table bits)
    (printer : CaiFuMixedPlanarPrinter P table W)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)
        ((caiFuMixedPlanarSourceProgram P table W printer).run input) =
      scalar ^ Fintype.card (CaiFuMixedRawExceptional P table
        ((caiFuMixedPlanarSourceCheckedProgram P table).run input)) *
      fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuCor76MixedLanguage P table) input := by
  change checkedRawCSPPartition (languageOfList P.palette.right)
      (caiFuMixedRawCheckedCode P table
        ((caiFuMixedPlanarSourceCheckedProgram P table).run input) W) =
    scalar ^ Fintype.card (CaiFuMixedRawExceptional P table
        ((caiFuMixedPlanarSourceCheckedProgram P table).run input)) *
      checkedRawCSPPartition (caiFuCor76MixedLanguage P table)
        ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
  rw [caiFuMixedRawCheckedCode_partition_scaled P table _ W scalar hW]
  rw [caiFuMixedRawSelectedCode_card_eq_exceptional]

/-- Recovery reads the original framed source row count and the
single oracle answer, then applies the fixed inverse scalar. -/
noncomputable def caiFuMixedPlanarRecoveryProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (scalar : P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table) × P.K) P.K
      (prodBitEncoding
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (caiFuCor76MixedLanguage P table)) P.bitEncoding)
      P.bitEncoding := by
  let sourceEncoding := fixedLanguageRawPlanarIncidenceSourceBitEncoding
    P (caiFuCor76MixedLanguage P table)
  let source := projectFirst sourceEncoding P.bitEncoding
  let answer := projectSecond sourceEncoding P.bitEncoding
  let checked := (caiFuMixedPlanarSourceCheckedProgram P table).comp source
  exact (caiFuMixedScalarRecoveryProgram P table scalar).comp
    (checked.fanout answer)

/-- The mixed planar recovery program recovers the value from the answer. -/
@[simp] theorem caiFuMixedPlanarRecoveryProgram_run
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (scalar : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) (answer : P.K) :
    (caiFuMixedPlanarRecoveryProgram P table scalar).run
        (input, answer) =
      (scalar⁻¹) ^ Fintype.card (CaiFuMixedRawExceptional P table
        ((caiFuMixedPlanarSourceCheckedProgram P table).run input)) *
          answer := by
  simp [caiFuMixedPlanarRecoveryProgram]

/-- One standard-TM2 query removes the exceptional ternary from
the public full-incidence planar source, conditional precisely on a
costed complete-planar-incidence printer for the mixed numeric code. -/
noncomputable def caiFuMixedPlanarStructuredFiniteQuery
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (W : OpenCSPWitness (languageOfList P.palette.right) 3)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (hW : ∀ bits, W.value bits = scalar * table bits)
    (printer : CaiFuMixedPlanarPrinter P table W) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right))
      P.bitEncoding P.bitEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuCor76MixedLanguage P table))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right)) :=
  ({ transformProgram := caiFuMixedPlanarSourceProgram P table W printer
     recoverProgram := caiFuMixedPlanarRecoveryProgram P table scalar
     correct := fun input => by
       rw [caiFuMixedPlanarRecoveryProgram_run]
       rw [caiFuMixedPlanarSourceProgram_value_scaled
         P table W scalar hW printer input]
       simp [hscalar] } :
    ProgramRecovery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right))
      P.bitEncoding P.bitEncoding
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (caiFuCor76MixedLanguage P table))
      (fixedLanguageRawPlanarIncidenceCSPValue P
        (languageOfList P.palette.right))).toStructuredFiniteQuery 0

/-- The mixed planar reduction makes the single query computed by the source program. -/
@[simp] theorem caiFuMixedPlanarStructuredFiniteQuery_queries
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (W : OpenCSPWitness (languageOfList P.palette.right) 3)
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (hW : ∀ bits, W.value bits = scalar * table bits)
    (printer : CaiFuMixedPlanarPrinter P table W)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuMixedPlanarStructuredFiniteQuery P table W
      scalar hscalar hW printer).queries input =
        [(caiFuMixedPlanarSourceProgram P table W printer).run input] := rfl

end SymPlGH.Bridge
