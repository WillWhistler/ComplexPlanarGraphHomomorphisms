module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedStructuredReduction
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicConstraintZeroGlobal
public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidateGrid
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed nullary evaluator for a zero-variable public CSP code

All valid constraints in a zero-variable code have empty scope and
nullary language signatures. A fixed finite lookup reads each public
label and the presented-field product program multiplies the entries.
The program is total on raw codes; its correctness concerns checked
zero-variable inputs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The value of a nullary signature label. Invalid or positive-arity
labels are assigned zero to keep the machine total on raw codes. -/
noncomputable def publicCSPNullaryValueAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (key : ℕ) : P.K :=
  if hkey : key < L.signatureCount then
    if harity : L.arity ⟨key, hkey⟩ = 0 then
      L.signature ⟨key, hkey⟩
        (fun port => Fin.elim0 (Fin.cast harity port))
    else 0
  else 0

/-- A constant-size fixed language table, indexed by the public
binary label. -/
noncomputable def publicCSPNullaryValueProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program ℕ P.K natBitEncoding (valueBitEncoding P) :=
  fixedFiniteValueTableProgram natBitEncoding (valueBitEncoding P)
    (List.range L.signatureCount) (publicCSPNullaryValueAt P L) 0

/-- The nullary value program returns the value of a nullary label. -/
theorem publicCSPNullaryValueProgram_run_valid
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (key : ℕ) (hkey : key < L.signatureCount) :
    (publicCSPNullaryValueProgram P L).run key =
      publicCSPNullaryValueAt P L key := by
  unfold publicCSPNullaryValueProgram
  exact fixedFiniteValueTableProgram_mem
    natBitEncoding (valueBitEncoding P) (List.range L.signatureCount)
    (publicCSPNullaryValueAt P L) 0 key
    (hmem := List.mem_range.mpr hkey)

/-- Read a public constraint's label and its fixed nullary table
entry. -/
noncomputable def publicCSPNullaryConstraintProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program RawConstraint P.K RawConstraint.bitEncoding
      (valueBitEncoding P) :=
  (publicCSPNullaryValueProgram P L).comp RawConstraint.labelProgram

/-- The nullary constraint program returns the nullary value of the label. -/
@[simp] theorem publicCSPNullaryConstraintProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (item : RawConstraint) :
    (publicCSPNullaryConstraintProgram P L).run item =
      (publicCSPNullaryValueProgram P L).run item.label := rfl

/-- The zero-variable value is printed by a standard TM2 field-list
product after a costed scan of the original constraint frames. -/
noncomputable def publicCSPZeroGlobalValueProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) :
    Program RawInstance P.K RawInstance.complexityBitEncoding
      (valueBitEncoding P) := by
  let factors := (mapFramedList
    (publicCSPNullaryConstraintProgram P L)).comp
      RawInstance.constraintListProgram
  let coordinates := (mapFramedList
    (presentation_value_encoding_adapters P).toCoordinatesProgram).comp
      factors
  exact (presentation_value_encoding_adapters P).toStatementProgram.comp
    (P.fieldListProduct.comp coordinates)

/-- The zero global value program computes the value of an instance with no variables. -/
@[simp] theorem publicCSPZeroGlobalValueProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (code : RawInstance) :
    (publicCSPZeroGlobalValueProgram P L).run code =
      (code.constraints.map fun item =>
        (publicCSPNullaryValueProgram P L).run item.label).prod := by
  simp [publicCSPZeroGlobalValueProgram,
    ValueEncodingAdapters.toCoordinatesProgram,
    ValueEncodingAdapters.toStatementProgram]
  rfl

end SymPlGH.Bridge
