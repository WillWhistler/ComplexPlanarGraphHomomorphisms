module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedZeroGlobalSemantic
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPurificationStructured
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Costed positive-width source for the total public CSP reduction

A checked zero-variable code is replaced by a fixed valid dummy code
only before invoking the positive-width physical compiler. The final
query selector discards that candidate. Positive-width codes retain
their literal raw bytes and all original constraint occurrences.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Project the unary declared variable count from a dimension-paid
raw CSP code. -/
noncomputable def RawInstance.variableCountUnaryProgram :
    Program RawInstance ℕ RawInstance.complexityBitEncoding
      unaryNatBitEncoding := by
  let I := listBitEncoding RawConstraint.bitEncoding
  let raw := projectFirst unaryNatBitEncoding I
  exact {
    run code := code.variableCount
    outputSize := by
      apply PolynomialOutputSize.transport_encoding
        (inputMap := RawInstance.serialise)
        (function := fun code : RawInstance => code.variableCount)
        (raw := raw.outputSize)
      · intro _; rfl
      · intro _; rfl
    polytime := by
      apply PolytimeComputable.transport_encoding
        (inputMap := RawInstance.serialise)
        (function := fun code : RawInstance => code.variableCount)
        (raw := raw.polytime)
      · intro _; rfl
      · intro _; rfl }

/-- The unary variable-count program reads the variable count of a raw instance. -/
@[simp] theorem RawInstance.variableCountUnaryProgram_run
    (code : RawInstance) :
    RawInstance.variableCountUnaryProgram.run code =
      code.variableCount := rfl

/-- A fixed checked code with one isolated variable and no factors.
It is used only as a well-typed unused physical compiler input. -/
def publicCSPPositiveDummy
    {d : ℕ} {K : Type} (L : WeightedLanguage K d) :
    PublicRepeatedInstanceInput L := by
  refine ⟨{ variableCount := 1, constraints := [] }, ?_⟩
  constructor
  · norm_num
  · constructor
    intro item hitem
    simp at hitem

/-- True precisely at global width zero. -/
noncomputable def publicCSPZeroGlobalTestProgram
    {d : ℕ} {K : Type} (L : WeightedLanguage K d) :
    Program (CheckedRawCSP L) Bool
      (checkedRawCSPBitEncoding L) boolBitEncoding := by
  let raw := Program.eraseSubtype RawInstance.complexityBitEncoding
    (fun code => code.WellFormed L.toIndexedArityFamily)
  let count := (unaryToBinary.comp
    RawInstance.variableCountUnaryProgram).comp raw
  let one := constant (checkedRawCSPBitEncoding L) natBitEncoding 1
  exact lessThan.comp (count.fanout one)

/-- The zero test program decides whether the instance has no variables. -/
@[simp] theorem publicCSPZeroGlobalTestProgram_run
    {d : ℕ} {K : Type} (L : WeightedLanguage K d)
    (source : CheckedRawCSP L) :
    (publicCSPZeroGlobalTestProgram L).run source =
      decide (source.val.variableCount = 0) := by
  change lessThan.run
    (unaryToBinary.run
      (RawInstance.variableCountUnaryProgram.run source.val), 1) = _
  rw [unaryToBinary_run,
    RawInstance.variableCountUnaryProgram_run, lessThan_run]
  simp only [Nat.lt_one_iff]

/-- Select the original checked code at positive width and a fixed
dummy at width zero; this raw-code selector is independently costed. -/
noncomputable def publicCSPPositiveRawSelectionProgram
    {d : ℕ} {K : Type} (L : WeightedLanguage K d) :
    Program (CheckedRawCSP L) RawInstance
      (checkedRawCSPBitEncoding L)
      RawInstance.complexityBitEncoding := by
  let rawEncoding := RawInstance.complexityBitEncoding
  let raw := Program.eraseSubtype rawEncoding
    (fun code => code.WellFormed L.toIndexedArityFamily)
  let dummy := constant (checkedRawCSPBitEncoding L)
    rawEncoding (publicCSPPositiveDummy L).val
  exact (selectByBool rawEncoding).comp
    ((publicCSPZeroGlobalTestProgram L).fanout
      (dummy.fanout raw))

/-- The selection program sends a source without variables to the dummy source and keeps the
    others. -/
@[simp] theorem publicCSPPositiveRawSelectionProgram_run
    {d : ℕ} {K : Type} (L : WeightedLanguage K d)
    (source : CheckedRawCSP L) :
    (publicCSPPositiveRawSelectionProgram L).run source =
      if source.val.variableCount = 0 then
        (publicCSPPositiveDummy L).val else source.val := by
  change (selectByBool RawInstance.complexityBitEncoding).run
    ((publicCSPZeroGlobalTestProgram L).run source,
      ((publicCSPPositiveDummy L).val, source.val)) = _
  rw [publicCSPZeroGlobalTestProgram_run, selectByBool_run]
  simp only [decide_eq_true_eq]

/-- A standard TM2 maps every checked source to a positive-width
source, preserving the original code verbatim when its width is
positive. -/
noncomputable def publicCSPPositiveSanitizerProgram
    {d : ℕ} {K : Type} (L : WeightedLanguage K d) :
    Program (CheckedRawCSP L) (PublicRepeatedInstanceInput L)
      (checkedRawCSPBitEncoding L)
      (publicRepeatedInstanceInputBitEncoding L) :=
  (publicCSPPositiveRawSelectionProgram L).certifyOutput (by
    intro source
    rw [publicCSPPositiveRawSelectionProgram_run]
    by_cases hzero : source.val.variableCount = 0
    · simpa only [ite_eq_left hzero] using
        (publicCSPPositiveDummy L).property
    · simp only [ite_eq_right hzero]
      exact ⟨Nat.pos_of_ne_zero hzero, source.property⟩)

/-- The sanitizer program replaces an instance without variables by the dummy positive instance and
    keeps every other instance. -/
@[simp] theorem publicCSPPositiveSanitizerProgram_run_val
    {d : ℕ} {K : Type} (L : WeightedLanguage K d)
    (source : CheckedRawCSP L) :
    ((publicCSPPositiveSanitizerProgram L).run source).val =
      if source.val.variableCount = 0 then
        (publicCSPPositiveDummy L).val else source.val := by
  exact publicCSPPositiveRawSelectionProgram_run L source

end SymPlGH.Bridge
