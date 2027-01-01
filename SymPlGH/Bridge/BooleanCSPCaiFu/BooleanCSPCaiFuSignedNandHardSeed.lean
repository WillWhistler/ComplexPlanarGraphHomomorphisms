module

public import SymPlGH.Problem.Binary.BinaryUnaryCSPWriter
public import SymPlGH.Problem.Counting.CountingPositiveOneInThreeSignedNandBridge
public import SymPlGH.Problem.GHPottsRationalPresentation
public import SymPlGH.Problem.Binary.BinaryUnaryCSPValue
public import PlanarHom.SignedNandFieldHardness

/-!
# A checked symmetric hard seed in numeric Boolean CSP form

The symmetric dichotomy cited as Cai–Fu Theorem 2.32 is a general
hardness theorem. Its proof is not reconstructed here. This module
instead transports the repository's independent planar signed-NAND
hard source into one fixed binary/unary Boolean CSP language. The
physical input remains a planar `MixedCode`; the costed
writer prints its exact numeric CSP constraints. A separate incidence
rotation compiler is needed before asserting hardness on the stronger
`FixedLanguageRawPlanarIncidenceSource` type.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open SymPlGH.GHStatement
open PlanarCounting.Statement
open PlanarHom.BiasedPositiveHardness

/-- The rational NAND interaction, with its symmetry checked on both
Boolean colours. -/
noncomputable def caiFuNandPresentation :
    SymPlGH.GHStatement.Presentation 2 where
  field := rationalExactField
  interaction := {
    table := nandFin
    symmetric := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        rfl
  }

/-- The sole unary label is the signed center activity `[1,-1]`.
The degree index is unused because the source can place this unary
at any chosen vertex. -/
noncomputable def caiFuNandUnaryPalette :
    FiniteDegreeWeightPalette caiFuNandPresentation
      (fun colour _ => negativeFin colour) 1 where
  unary := fun _ => negativeFin
  label := fun _ => 0
  agrees := by intro colour degree; rfl

/-- The fixed symmetric binary NAND and signed unary language. -/
noncomputable abbrev caiFuNandUnaryLanguage :
    WeightedLanguage ℚ 2 :=
  binaryUnaryLanguage caiFuNandUnaryPalette

/-- Keep the complete source mixed word, including its planarity
certificate. Its edge and unary occurrences are distinct. -/
abbrev CaiFuSignedNandPlanarSource :=
  {g : MixedCode // g.PlanarValid 1 1}

/-- The public source word retains the complete planar mixed code.
Its planarity predicate is the one checked by the independent
signed-NAND compiler. -/
noncomputable abbrev caiFuSignedNandSourceEncoding :=
  SymPlGH.BitEncoding.restrict
    MixedCode.encoding.toFinEncoding (MixedCode.PlanarValid 1 1)

/-- A standard-TM2 program prints the checked numeric CSP source from
the planar mixed code, preserving every vertex and occurrence. -/
noncomputable def caiFuSignedNandNumericWriter :
    Program CaiFuSignedNandPlanarSource
      (CheckedRawCSP caiFuNandUnaryLanguage)
      caiFuSignedNandSourceEncoding
      (checkedRawCSPBitEncoding caiFuNandUnaryLanguage) :=
  mixedToBinaryUnaryCheckedProgram caiFuNandUnaryPalette

/-- The signed NAND writer computes the binary-unary raw code. -/
@[simp] theorem caiFuSignedNandNumericWriter_run_val
    (input : CaiFuSignedNandPlanarSource) :
    (caiFuSignedNandNumericWriter.run input).val =
      mixedToBinaryUnaryRaw input.val := rfl

end SymPlGH.Bridge
