module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedMixedWriter
public import SymPlGH.Bridge.EncodedRecoveryProgram
public import PlanarHom.LocalProgramBridge

/-!
# Transfer from a supplied mixed-language evaluator

The exact fielded writer carries the plane and finite-label promises
as proof-only data. Any polynomial-time evaluator for that fixed mixed
language therefore evaluates the official fielded two-sorted problem.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH
open SymPlGH.Complexity.Structured

noncomputable section

/-- The promise on mixed codes for fielded inputs: planar valid with one binary label and the field
    and shore unary labels. -/
def FieldedMixedPromise
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (code : MixedCode) : Prop :=
  code.PlanarValid 1
    (P.leftFields.length + P.rightFields.length + 2)

/-- The mixed codes satisfying the fielded promise. -/
abbrev FieldedMixedInput
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :=
  {code : MixedCode // FieldedMixedPromise P code}

/-- The bit encoding of `FieldedMixedInput P`. -/
def fieldedMixedBits
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    SymPlGH.BitEncoding (FieldedMixedInput P) :=
  SymPlGH.BitEncoding.restrict
    MixedCode.encoding.toFinEncoding (FieldedMixedPromise P)

/-- A fielded input as a fielded mixed input. -/
def FieldedInput.toFieldedMixedInput
    {leftColours rightColours : ℕ}
    {P : Presentation leftColours rightColours}
    (input : FieldedInput P) : FieldedMixedInput P :=
  ⟨input.fieldedMixedCode, input.fieldedMixedCode_planarValid⟩

/-- The public fielded graph and mark rows become a checked planar
mixed-language instance at polynomial bit cost. -/
def fieldedMixedInputProgram
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) :
    Program (FieldedInput P) (FieldedMixedInput P)
      (fieldedInputBits P) (fieldedMixedBits P) := by
  have hraw := FieldedInput.public_to_fieldedMixed_polytime P
  have hcert : FP
      (BitEncoding.ofLocal (fieldedInputBits P))
      (MixedCode.encoding.restrict (FieldedMixedPromise P))
      (FieldedInput.toFieldedMixedInput :
        FieldedInput P → FieldedMixedInput P) :=
    hraw.transportOutput (by intro input; rfl)
  exact hcert.toLocalProgram (fieldedMixedBits P)
    (by intro input; rfl)

/-- Running `fieldedMixedInputProgram` on `input` returns `input.toFieldedMixedInput`. -/
@[simp] theorem fieldedMixedInputProgram_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P) :
    (fieldedMixedInputProgram P).run input =
      input.toFieldedMixedInput := rfl

/-- The value of a fielded mixed input in the fixed mixed language. -/
def fieldedMixedInputValue
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedMixedInput P) : P.field.K :=
  input.val.evaluate input.property.1
    (fun _ : Fin 1 =>
      P.symmetricBlockPresentation.interaction.table)
    (PlanarHom.PrescribedDomains.extendedUnaries P.fieldUnary
      (PlanarHom.FixedRealRootRestrictions.Bipartite.domains
        (colourSide (leftColours := leftColours)
          (rightColours := rightColours))))
    (fun _ => 1)

/-- A supplied exact evaluator for the fixed, promised mixed
language yields an exact evaluator on the official fielded input word. -/
def fieldedValueProgramOfMixed
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (algorithm : SymPlGH.Complexity.PolytimeComputable
      (fieldedMixedBits P)
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (fieldedMixedInputValue P)) :
    Program (FieldedInput P) P.field.K
      (fieldedInputBits P)
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation) :=
  (Program.ofPolytime _ _ (fieldedMixedInputValue P)
    algorithm).comp (fieldedMixedInputProgram P)

/-- The program built from a mixed evaluator computes the fielded value. -/
@[simp] theorem fieldedValueProgramOfMixed_run
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (algorithm : SymPlGH.Complexity.PolytimeComputable
      (fieldedMixedBits P)
      (SymPlGH.Bridge.valueBitEncoding
        P.field.toValueCodecPresentation)
      (fieldedMixedInputValue P))
    (input : FieldedInput P) :
    (fieldedValueProgramOfMixed P algorithm).run input =
      fieldedValue P input := by
  change fieldedMixedValue P input = fieldedValue P input
  exact fieldedMixedValue_eq_fieldedValue P input

end
end SymPlGH.TwoSorted
