module

public import SymPlGH.Bridge.Group.GroupCopyScaledMarkDiagonal
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPGeneralRecovery
public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPSeedTable
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed recovery for fixed projective diagonal seeds

Each fixed CSP language label has an actual diagonal gadget whose
matrix is a known unit multiple of the wanted table. The physical
compiler can use those gadgets as exact seeds for the correspondingly
scaled language. The scalar correction is a source-only product over
the public occurrence labels, computed and divided in the supplied
exact field presentation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The language with each signature multiplied by its fixed seed
scalar. Zeros remain zeros, and the arity family is literally the same. -/
def scaledWeightedLanguage
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d)
    (units : (label : Fin L.signatureCount) → Fˣ) :
    WeightedLanguage F d where
  signatureCount := L.signatureCount
  arity := L.arity
  signature label input := (units label : F) * L.signature label input

/-- Scaling a language keeps the arities. -/
@[simp] theorem scaledWeightedLanguage_arity
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d)
    (units : (label : Fin L.signatureCount) → Fˣ)
    (label : Fin L.signatureCount) :
    (scaledWeightedLanguage L units).arity label = L.arity label := rfl

/-- A projectively scaled actual copied mark becomes an exact seed
for the scaled language. This uses the public seed compiler
without changing its gadget or encoding conventions. -/
noncomputable def FixedActualCSPSeedResources.ofScaledCopiedMarks
    {F : Type} [Field F] {d : ℕ}
    (palette : Palette F d) (L : WeightedLanguage F d)
    (copied : (label : Fin L.signatureCount) →
      ActualCopiedMarkDiagonalScaled palette (L.signature label)) :
    FixedActualCSPSeedResources palette
      (scaledWeightedLanguage L fun label => (copied label).scalar) where
  seed label := (copied label).actual
  seedMatrix label := by
    change (copied label).actual.val.operatorMatrix =
      Matrix.diagonal (fun input =>
        ((copied label).scalar : F) * L.signature label input)
    rw [(copied label).matrix_scaled]
    ext row column
    by_cases h : row = column <;>
      simp [h]

/-- Total fixed-key lookup of a seed scalar, using one on malformed
labels so the machine remains total on raw words. -/
def fixedSeedScalarAt
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d)
    (units : (label : Fin L.signatureCount) → Fˣ)
    (key : ℕ) : F :=
  if h : key < L.signatureCount then (units ⟨key, h⟩ : F) else 1

/-- Standard TM2 lookup for one public numeric label. -/
noncomputable def fixedSeedScalarProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (units : (label : Fin L.signatureCount) → P.Kˣ) :
    Program RawConstraint P.K RawConstraint.bitEncoding P.bitEncoding :=
  (fixedFiniteValueTableProgram natBitEncoding P.bitEncoding
    (List.range L.signatureCount)
    (fixedSeedScalarAt L units) 1).comp RawConstraint.labelProgram

/-- The seed scalar program reads the seed scalar of a constraint label. -/
@[simp] theorem fixedSeedScalarProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (units : (label : Fin L.signatureCount) → P.Kˣ)
    (item : RawConstraint) :
    (fixedSeedScalarProgram P L units).run item =
      fixedSeedScalarAt L units item.label := by
  by_cases h : item.label < L.signatureCount
  · unfold fixedSeedScalarProgram
    rw [Program.comp_run, RawConstraint.labelProgram_run,
      fixedFiniteValueTableProgram_mem
        (hmem := List.mem_range.mpr h)]
  · unfold fixedSeedScalarProgram
    rw [Program.comp_run, RawConstraint.labelProgram_run,
      fixedFiniteValueTableProgram_run]
    have hnotmem : item.label ∉ List.range L.signatureCount := by
      simpa using h
    rw [List.idxOf_eq_length_iff.mpr hnotmem]
    simp [fixedSeedScalarAt, h]

/-- Source-paid product of the fixed seed scalars, one per literal
constraint occurrence. The framed map and presented-field product are
standard polynomial-time TM2 programs. -/
noncomputable def publicFixedSeedScalarProductProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (units : (label : Fin L.signatureCount) → P.Kˣ) :
    Program (PublicGeneralInstanceInput L) P.K
      (publicGeneralInstanceInputBitEncoding L) P.bitEncoding :=
  (P.fieldListProduct.comp
    ((mapFramedList (fixedSeedScalarProgram P L units)).comp
      RawInstance.constraintListProgram)).restrictInput
        (predicate := PublicGeneralInstanceValid L)

/-- The scalar product program multiplies the seed scalars of all constraints. -/
@[simp] theorem publicFixedSeedScalarProductProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (units : (label : Fin L.signatureCount) → P.Kˣ)
    (source : PublicGeneralInstanceInput L) :
    (publicFixedSeedScalarProductProgram P L units).run source =
      (source.val.constraints.map fun item =>
        fixedSeedScalarAt L units item.label).prod := by
  simp only [publicFixedSeedScalarProductProgram,
    Program.restrictInput_run, Program.comp_run,
    Presentation.fieldListProduct_run,
    mapFramedList_run, RawInstance.constraintListProgram_run]
  have hfun : (fixedSeedScalarProgram P L units).run =
      fun item => fixedSeedScalarAt L units item.label := by
    funext item
    exact fixedSeedScalarProgram_run P L units item
  rw [hfun]

/-- Exact presented-field division by the source-computable product
of the per-label seed scalars. -/
noncomputable def publicFixedSeedScalarRecoveryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (units : (label : Fin L.signatureCount) → P.Kˣ) :
    Program (PublicGeneralInstanceInput L × P.K) P.K
      (prodBitEncoding (publicGeneralInstanceInputBitEncoding L)
        P.bitEncoding) P.bitEncoding := by
  let S := publicGeneralInstanceInputBitEncoding L
  let Input := prodBitEncoding S P.bitEncoding
  let source : Program _ _ Input S := projectFirst S P.bitEncoding
  let answer : Program _ _ Input P.bitEncoding :=
    projectSecond S P.bitEncoding
  let scalar := (publicFixedSeedScalarProductProgram P L units).comp source
  exact P.divisionProgram.comp (answer.fanout scalar)

/-- The recovery program divides the answer by the product of the seed scalars. -/
@[simp] theorem publicFixedSeedScalarRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (units : (label : Fin L.signatureCount) → P.Kˣ)
    (source : PublicGeneralInstanceInput L)
    (answer : P.K) :
    (publicFixedSeedScalarRecoveryProgram P L units).run
      (source, answer) =
        answer /
          (publicFixedSeedScalarProductProgram P L units).run source := rfl

/-- The full checked source, including zero-variable instances, is
well formed for the scaled language with the same erased certificate. -/
def checkedRawCSPToScaled
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d)
    (units : (label : Fin L.signatureCount) → Fˣ)
    (source : CheckedRawCSP L) :
    CheckedRawCSP (scaledWeightedLanguage L units) :=
  ⟨source.val, source.property⟩

/-- Reinterpreting the checked source for the scaled language prints
identical raw bytes. -/
noncomputable def checkedRawCSPToScaledProgram
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d)
    (units : (label : Fin L.signatureCount) → Fˣ) :
    Program (CheckedRawCSP L)
      (CheckedRawCSP (scaledWeightedLanguage L units))
      (checkedRawCSPBitEncoding L)
      (checkedRawCSPBitEncoding (scaledWeightedLanguage L units)) := by
  let source := checkedRawCSPBitEncoding L
  let target := checkedRawCSPBitEncoding
    (scaledWeightedLanguage L units)
  have hpoly : PolytimeComputable source target
      (checkedRawCSPToScaled L units) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (raw := identity_polytime source)
    · intro code
      rfl
    · intro code
      rfl
  exact Program.ofPolytime source target
    (checkedRawCSPToScaled L units) hpoly

/-- The scaling program computes the scaled checked CSP. -/
@[simp] theorem checkedRawCSPToScaledProgram_run
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d)
    (units : (label : Fin L.signatureCount) → Fˣ)
    (source : CheckedRawCSP L) :
    (checkedRawCSPToScaledProgram L units).run source =
      checkedRawCSPToScaled L units source := rfl

/-- The exact field product over all labels of a checked source is a
standard polynomial-time program, including at zero variable count. -/
noncomputable def checkedFixedSeedScalarProductProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (units : (label : Fin L.signatureCount) → P.Kˣ) :
    Program (CheckedRawCSP L) P.K
      (checkedRawCSPBitEncoding L) P.bitEncoding :=
  (P.fieldListProduct.comp
    ((mapFramedList (fixedSeedScalarProgram P L units)).comp
      RawInstance.constraintListProgram)).restrictInput
        (predicate := fun code =>
          code.WellFormed L.toIndexedArityFamily)

/-- The checked scalar product program multiplies the seed scalars of all constraints. -/
@[simp] theorem checkedFixedSeedScalarProductProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (units : (label : Fin L.signatureCount) → P.Kˣ)
    (source : CheckedRawCSP L) :
    (checkedFixedSeedScalarProductProgram P L units).run source =
      (source.val.constraints.map fun item =>
        fixedSeedScalarAt L units item.label).prod := by
  simp only [checkedFixedSeedScalarProductProgram,
    Program.restrictInput_run, Program.comp_run,
    Presentation.fieldListProduct_run,
    mapFramedList_run, RawInstance.constraintListProgram_run]
  have hfun : (fixedSeedScalarProgram P L units).run =
      fun item => fixedSeedScalarAt L units item.label := by
    funext item
    exact fixedSeedScalarProgram_run P L units item
  rw [hfun]

/-- Costed division from a scaled checked-CSP answer to the original
checked-CSP value. -/
noncomputable def checkedFixedSeedScalarRecoveryProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (units : (label : Fin L.signatureCount) → P.Kˣ) :
    Program (CheckedRawCSP L × P.K) P.K
      (prodBitEncoding (checkedRawCSPBitEncoding L) P.bitEncoding)
      P.bitEncoding := by
  let S := checkedRawCSPBitEncoding L
  let Input := prodBitEncoding S P.bitEncoding
  let source : Program _ _ Input S := projectFirst S P.bitEncoding
  let answer : Program _ _ Input P.bitEncoding :=
    projectSecond S P.bitEncoding
  let scalar := (checkedFixedSeedScalarProductProgram P L units).comp source
  exact P.divisionProgram.comp (answer.fanout scalar)

/-- The checked recovery program divides the answer by the product of the seed scalars. -/
@[simp] theorem checkedFixedSeedScalarRecoveryProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (units : (label : Fin L.signatureCount) → P.Kˣ)
    (source : CheckedRawCSP L) (answer : P.K) :
    (checkedFixedSeedScalarRecoveryProgram P L units).run
      (source, answer) =
        answer /
          (checkedFixedSeedScalarProductProgram P L units).run source := rfl

end SymPlGH.Bridge
