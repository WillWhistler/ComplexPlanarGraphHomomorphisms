module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedFixedBoundedQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualEvenDoubleOneSource
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Reduction.StructuredFiniteQueryValueEncoding

/-!
# Remove one actual double-one row at a fixed parity arity bound

The selected-table path first uses one named scaled double-one right
symbol. If that same ordered two-port table is an actual boundary of
the bounded original palette, the checked binary-core substitution
removes every use of the named symbol. Both stages are source-paid
structured finite queries on one fixed finite presentation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Reduction.Exact
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The two fixed presentations have literally equal palettes, even
though their dependent presentation records are not definitionally
equal because one left list contains an appended empty list. -/
theorem caiFuBoundedRightExtension_palette
    (P : Presentation 2) (maxArity : ℕ)
    (sig : Statement.Signature P.K 2) :
    (caiFuBoundedEQcPresentation (P.extend [] [sig]) maxArity).palette =
      ((caiFuBoundedEQcPresentation P maxArity).extend [] [sig]).palette := by
  simp [caiFuBoundedEQcPresentation, caiFuBoundedEQcPalette,
    Presentation.extend, Palette.extend]

/-- Identity on the physical raw code between the two equal finite
palettes, paid in the official planar-input encoding. -/
noncomputable def caiFuBoundedRightExtensionPlaneCastProgram
    (P : Presentation 2) (maxArity : ℕ)
    (sig : Statement.Signature P.K 2) :
    Program
      (PlaneInput (caiFuBoundedEQcPresentation
        (P.extend [] [sig]) maxArity))
      (PlaneInput ((caiFuBoundedEQcPresentation P maxArity).extend [] [sig]))
      (planeInputBitEncoding (caiFuBoundedEQcPresentation
        (P.extend [] [sig]) maxArity))
      (planeInputBitEncoding
        ((caiFuBoundedEQcPresentation P maxArity).extend [] [sig])) := by
  let sourcePres := caiFuBoundedEQcPresentation
    (P.extend [] [sig]) maxArity
  let targetPres := (caiFuBoundedEQcPresentation P maxArity).extend [] [sig]
  let output (input : PlaneInput sourcePres) : PlaneInput targetPres :=
    ⟨input.val, by
      have hpal : sourcePres.palette = targetPres.palette :=
        caiFuBoundedRightExtension_palette P maxArity sig
      exact ⟨hpal ▸ input.property.1, input.property.2⟩⟩
  have hpoly : PolytimeComputable
      (planeInputBitEncoding sourcePres)
      (planeInputBitEncoding targetPres) output := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := output)
      (raw := (Program.identity
        (planeInputBitEncoding sourcePres)).polytime)
    · intro input; rfl
    · intro input; rfl
  exact Program.ofPolytime _ _ output hpoly

/-- The plane cast program for the bounded right extension keeps the underlying plane input. -/
@[simp] theorem caiFuBoundedRightExtensionPlaneCastProgram_run_val
    (P : Presentation 2) (maxArity : ℕ)
    (sig : Statement.Signature P.K 2)
    (input : PlaneInput (caiFuBoundedEQcPresentation
      (P.extend [] [sig]) maxArity)) :
    ((caiFuBoundedRightExtensionPlaneCastProgram
      P maxArity sig).run input).val = input.val := rfl

/-- The plane cast program for the bounded right extension preserves the value. -/
theorem caiFuBoundedRightExtensionPlaneCastProgram_value
    (P : Presentation 2) (maxArity : ℕ)
    (sig : Statement.Signature P.K 2)
    (input : PlaneInput (caiFuBoundedEQcPresentation
      (P.extend [] [sig]) maxArity)) :
    planarHolantTarget
        ((caiFuBoundedEQcPresentation P maxArity).extend [] [sig])
        ((caiFuBoundedRightExtensionPlaneCastProgram
          P maxArity sig).run input) =
      planarHolantTarget
        (caiFuBoundedEQcPresentation (P.extend [] [sig]) maxArity)
        input := by
  simp only [planarHolantTarget,
    caiFuBoundedRightExtensionPlaneCastProgram_run_val]
  congr 1
  exact (caiFuBoundedRightExtension_palette P maxArity sig).symm

end SymPlGH.Bridge
