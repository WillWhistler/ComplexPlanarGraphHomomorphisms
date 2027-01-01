module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableInverseWriter
public import SymPlGH.Problem.Language
public import SymPlGH.Problem.CSPEncoding
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.EncodingTransport

/-!
# Fixed finite physical seed palette for one CSP language

The language is fixed. For each of its finitely many signature labels,
the compiler carries one complete actual diagonal gadget whose width
is the signature arity and whose matrix is the signature table. This
is a genuine physical resource hypothesis. The fixed table lookup is
a standard TM2 and needs no per-instance seed code in its source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- One actual diagonal seed per label in a fixed finite language.
The equality is exact; any projective seed scalar must be incorporated
in `L` or tracked in a more general resource record. -/
structure FixedActualCSPSeedResources
    (palette : Palette F d) (L : WeightedLanguage F d) where
  seed : (label : Fin L.signatureCount) →
    ActualPaletteFixedWidthOperator palette (L.arity label)
  seedMatrix : ∀ label,
    (seed label).val.operatorMatrix =
      Matrix.diagonal (L.signature label)

namespace FixedActualCSPSeedResources

variable {palette : Palette F d} {L : WeightedLanguage F d}

def defaultSeedCode : ActualPaletteAnyWidthOperator palette :=
  ⟨⟨0, OrderedGadget.identity F d 0⟩,
    (paletteRectangularGadgetClass palette).identity_mem 0⟩

/-- A total fixed lookup table; only valid labels have a specified
semantic interpretation. The invalid-label default is an actual
zero-width identity code, so the machine is total on raw words. -/
noncomputable def seedCodeAt
    (R : FixedActualCSPSeedResources palette L)
    (key : ℕ) : ActualPaletteAnyWidthOperator palette :=
  if h : key < L.signatureCount then
    (R.seed ⟨key, h⟩).asAnyWidth
  else
    defaultSeedCode

/-- A fixed finite-key table lookup emits the complete actual seed
gadget code associated with the public numeric language label. -/
noncomputable def seedCodeProgram
    (R : FixedActualCSPSeedResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program ℕ (ActualPaletteAnyWidthOperator palette)
      natBitEncoding
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) :=
  fixedFiniteValueTableProgram natBitEncoding
    (actualPaletteAnyWidthOperatorBitEncoding palette
      signatureEncoding)
    (List.range L.signatureCount) R.seedCodeAt
    defaultSeedCode

/-- The seed code printed for a valid language key is a valid code. -/
theorem seedCodeProgram_run_valid
    (R : FixedActualCSPSeedResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (key : ℕ) (hkey : key < L.signatureCount) :
    (R.seedCodeProgram signatureEncoding).run key =
      (R.seed ⟨key, hkey⟩).asAnyWidth := by
  unfold seedCodeProgram
  rw [fixedFiniteValueTableProgram_mem
    (hmem := List.mem_range.mpr hkey)]
  simp [seedCodeAt, hkey]

end FixedActualCSPSeedResources

/-- Project the literal binary label field of a raw constraint. -/
noncomputable def RawConstraint.labelProgram :
    Program RawConstraint ℕ RawConstraint.bitEncoding
      natBitEncoding where
  run item := item.label
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawConstraint.serialise)
      (function := fun item : RawConstraint => item.label)
      (raw := (projectFirst natBitEncoding
        (listBitEncoding natBitEncoding)).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawConstraint.serialise)
      (function := fun item : RawConstraint => item.label)
      (raw := (projectFirst natBitEncoding
        (listBitEncoding natBitEncoding)).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The label program reads the label of a raw constraint. -/
@[simp] theorem RawConstraint.labelProgram_run
    (item : RawConstraint) :
    RawConstraint.labelProgram.run item = item.label := rfl

/-- The per-occurrence public writer first reads the literal label,
then selects the fixed physical seed code. -/
noncomputable def FixedActualCSPSeedResources.publicSeedProgram
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPSeedResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program RawConstraint (ActualPaletteAnyWidthOperator palette)
      RawConstraint.bitEncoding
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) :=
  (R.seedCodeProgram signatureEncoding).comp
    RawConstraint.labelProgram

/-- The public seed program prints the seed gadget of the first constraint's label. -/
@[simp] theorem FixedActualCSPSeedResources.publicSeedProgram_run
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPSeedResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (item : RawConstraint) :
    (R.publicSeedProgram signatureEncoding).run item =
      (R.seedCodeProgram signatureEncoding).run item.label := rfl

end SymPlGH.Bridge
