module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZPlanarCoverHardness
public import PlanarHom.ProperColoringNaturalReduction
public import PlanarHom.LocalProgramBridge

/-!
# Public planar cover hardness in the XZZ rational answer codec

The public graph query is unchanged. Its natural vertex-cover count is read
from the exact one-coordinate rational field word by a paid TM2 program.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarCounting.Statement
open SymPlGH.GHStatement
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

noncomputable abbrev BooleanCSPCaiFuXZZPlanarCoverRationalHardness.XZZQBits :=
  (numberFieldEncoding rationalExactField.planarHomBasis).toFinEncoding
open BooleanCSPCaiFuXZZPlanarCoverRationalHardness

private theorem xzzRationalBasisCode_eq_source (value : ℚ) :
    (numberFieldEncoding rationalExactField.planarHomBasis).encode value =
      (numberFieldEncoding
        PlanarHom.ProperColoringPottsReduction.rationalBasis).encode value := by
  change (rationalCoordinates 1).encode
      (rationalExactField.planarHomBasis.equivFun value) =
    (rationalCoordinates 1).encode
      (PlanarHom.ProperColoringPottsReduction.rationalBasis.equivFun value)
  rw [rationalExactField.planarHomBasis_coordinates]
  rfl

/-- Read a nonnegative integer from the exact rational field answer.
The program is total on arbitrary rational oracle replies. -/
theorem xzz_extract_natural_fp :
    FP (numberFieldEncoding rationalExactField.planarHomBasis)
      BitEncoding.nat (fun value : ℚ => value.num.natAbs) :=
  (PlanarHom.ProperColoringPottsReduction.fp_extractNatural).transportInput
    id (fun value => (xzzRationalBasisCode_eq_source value).symm)

/-- The program reading a natural number from its rational code. -/
noncomputable def xzzRationalCoverToNaturalProgram :
    Program ℚ ℕ XZZQBits natBitEncoding :=
  xzz_extract_natural_fp.toLocalProgram natBitEncoding (by intro _; rfl)

/-- The conversion program returns the natural number of a natural-valued rational. -/
@[simp] theorem xzzRationalCoverToNaturalProgram_natCast (value : ℕ) :
    xzzRationalCoverToNaturalProgram.run (value : ℚ) = value := by
  have hrun : xzzRationalCoverToNaturalProgram.run (value : ℚ) =
      (value : ℚ).num.natAbs :=
    FP.toLocalProgram_run natBitEncoding xzz_extract_natural_fp
      (by intro _; rfl) (value : ℚ)
  exact hrun.trans
    (PlanarHom.ProperColoringPottsReduction.extractNatural_natCast value)

/-- One unchanged public graph query converts the rational XZZ answer
to the ordinary natural vertex-cover count. -/
noncomputable def xzzNaturalToRationalCoverFiniteQuery :
    StructuredFiniteQuery publicInputBits.toFinEncoding
      publicInputBits.toFinEncoding natBitEncoding XZZQBits
      xzzPublicPlaneCoverNat caiFuXZZGeneralPublicCoverValue :=
  ({ transformProgram := Program.identity publicInputBits.toFinEncoding
     recoverProgram := xzzRationalCoverToNaturalProgram.comp
       (projectSecond publicInputBits.toFinEncoding XZZQBits)
     correct := by
       intro source
       change xzzRationalCoverToNaturalProgram.run
         (caiFuXZZGeneralPublicCoverValue source) =
           xzzPublicPlaneCoverNat source
       rw [← xzzPublicPlaneCoverNat_cast,
         xzzRationalCoverToNaturalProgram_natCast] } :
    ProgramRecovery publicInputBits.toFinEncoding
      publicInputBits.toFinEncoding natBitEncoding XZZQBits
      xzzPublicPlaneCoverNat caiFuXZZGeneralPublicCoverValue)
    |>.toStructuredFiniteQuery 0

/-- Unconditional repository counting hardness of the exact rational
public planar-cover oracle used by the XZZ Fig. 3 source. -/
theorem xzzPublicPlaneCoverRational_encodedHard
    (problem : SymPlGH.Statement.CountingProblem) :
    Nonempty (StructuredFiniteQuery
      SymPlGH.bitstringEncoding publicInputBits.toFinEncoding
      SymPlGH.natBitEncoding XZZQBits
      problem.count caiFuXZZGeneralPublicCoverValue) := by
  obtain ⟨initial⟩ := xzzPublicPlaneCoverNat_encodedHard problem
  exact ⟨xzzNaturalToRationalCoverFiniteQuery.comp initial⟩

end SymPlGH.Bridge
