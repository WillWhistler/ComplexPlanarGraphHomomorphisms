module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryCompiledNumericModes

/-!
# Exact mode-order equivalence for an ordinary supported term

The left domain is the compiler's vertex-interleaved mode word. The
right domain is the complementary principal matrix's actual row set.
The finite equivalence follows from the proved numeric injection,
support inclusion, and cardinality equality. It is the order datum
needed by the local-block Pfaffian theorem; the matrix entry law
remains separate.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Algorithm.Pfaffian.Gaussian
open scoped Classical

/-- One vertex-word position, interpreted as an actual row of the
complementary principal matrix. -/
noncomputable def ordinaryCompiledPrincipalModeAt
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (hsupported : OrdinaryChartSupported (P := P)
      code assignment)
    (mask : Finset (Fin code.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask)
    (index : Fin (interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)).length) :
    {mode : Fin (2 * (code.edgeCount +
      ordinaryAuxiliaryPairCount tables code)) //
      mode ∈ canonicalFockModesOutsideMask
        (physicalMaskEmbedding
          (auxiliaryPairs :=
            ordinaryAuxiliaryPairCount tables code) mask)} := by
  let word := interleavedModeBlocks
    (ordinaryCompiledModeBlocks tables code assignment)
  let letter := word.get index
  have hletter : letter ∈ word := List.get_mem word index
  exact ⟨⟨ordinaryCompilerModeNumber letter,
      ordinarySupportedNumericMode_lt
        tables code hcode assignment hsupported
          letter hletter⟩,
    ordinarySupportedNumericMode_mem_principal
      tables code hcode assignment hsupported
        mask hoccupation letter hletter⟩

/-- The principal mode at a position of the compiled order has value the compiler mode number of
    the interleaved mode at that position. -/
@[simp] theorem ordinaryCompiledPrincipalModeAt_value
    {P : Presentation 2}
    (tables : OrdinaryBorderedMatchgatePalette P)
    (code : RawCode)
    (hcode : code.WellFormed P.palette)
    (assignment : Fin code.edgeCount → Fin 2)
    (hsupported : OrdinaryChartSupported (P := P)
      code assignment)
    (mask : Finset (Fin code.edgeCount))
    (hoccupation : ordinaryOccupationBits assignment =
      ordinaryOccupationOfWireMask mask)
    (index : Fin (interleavedModeBlocks
      (ordinaryCompiledModeBlocks tables code assignment)).length) :
    ((ordinaryCompiledPrincipalModeAt tables code hcode
      assignment hsupported mask hoccupation index).val :
      Fin (2 * (code.edgeCount +
        ordinaryAuxiliaryPairCount tables code))).val =
      ordinaryCompilerModeNumber
        ((interleavedModeBlocks
          (ordinaryCompiledModeBlocks tables code assignment)).get index) := rfl

end SymPlGH.Bridge.Gaussian
