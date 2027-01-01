module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctWholeBudget
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Source-paid uniform cap for the distinct-scope CSP word

The complete public CSP word contains a unary variable count and a
framed occurrence list.  This module bounds the physical prefix cap
by a fixed monomial in that word length, and prints the monomial in
unary with an ordinary standard TM2 program.  The coefficient depends
only on the fixed physical resource bundle and signature presentation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- Any actual permutation-table route at width at most the complete
source length has cubic structural size, with a fixed local-code
coefficient. -/
theorem actualTableRouteItemBound_le_sourceCube
    (width localBudget sourceSize : ℕ)
    (hwidth : width ≤ sourceSize) :
    actualTableRouteItemBound width localBudget ≤
      (16 + 3 * localBudget) * (sourceSize + 1) ^ 3 := by
  let S := sourceSize + 1
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hw : width ≤ S := by dsimp [S]; omega
  have hsegment : 2 * (width - 1) + 1 ≤ 3 * S := by omega
  have hlocal : 4 * width + localBudget ≤
      (4 + localBudget) * S := by
    have := Nat.mul_le_mul_right 4 hw
    nlinarith
  have hprod :
      width * (2 * (width - 1) + 1) *
          (4 * width + localBudget) ≤
        S * (3 * S) * ((4 + localBudget) * S) := by
    exact Nat.mul_le_mul
      (Nat.mul_le_mul hw hsegment) hlocal
  have hlinear : 4 * width ≤ 4 * S ^ 3 := by
    have hs3 : S ≤ S ^ 3 := by
      nlinarith [sq_nonneg (S : ℤ)]
    exact (Nat.mul_le_mul_left 4 hw).trans
      (Nat.mul_le_mul_left 4 hs3)
  change 4 * width +
      width * (2 * (width - 1) + 1) *
        (4 * width + localBudget) ≤
      (16 + 3 * localBudget) * S ^ 3
  calc
    _ ≤ 4 * S ^ 3 +
        S * (3 * S) * ((4 + localBudget) * S) :=
      Nat.add_le_add hlinear hprod
    _ = (16 + 3 * localBudget) * S ^ 3 := by ring

/-- The fixed compiler resource coefficient for every distinct-scope
physical factor.  Its only variable ingredient is the public width. -/
noncomputable def FixedActualCSPRoutingResources.distinctGeneratorCoefficient
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L) : ℕ :=
  36 + 3 * R.crossing.val.itemCount +
    3 * R.inverseCrossing.val.itemCount + R.seedItemBudget

/-- A fixed coefficient for the complete source-paid unary cap. The
exponent `54` comes from the proved degree-18 word cap and cubic local
factor budget; no search bound or instance-specific physical metadata
is included. -/
noncomputable def FixedActualCSPRoutingResources.distinctSourceCapCoefficient
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) : ℕ :=
  (2 * (2001 *
      (((2 * paletteSignatureEncodedBound palette
          signatureEncoding + 5) * 1001 + 1) ^ 3)) + 3) *
    (R.distinctGeneratorCoefficient + 7) ^ 18

/-- The bare public CSP encoding alone prints a uniform unary cap.
The fixed physical resource bundle contributes only compile-time
constants. -/
noncomputable def FixedActualCSPRoutingResources.distinctSourceCapProgram
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (PublicDistinctInstanceInput L) ℕ
      (publicDistinctInstanceInputBitEncoding L)
      unaryNatBitEncoding :=
  physicalMonomialBudget (publicDistinctInstanceInputBitEncoding L)
    (R.distinctSourceCapCoefficient signatureEncoding) 54

/-- The source cap program computes the distinct source cap. -/
@[simp] theorem FixedActualCSPRoutingResources.distinctSourceCapProgram_run
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : PublicDistinctInstanceInput L) :
    (R.distinctSourceCapProgram signatureEncoding).run source =
      R.distinctSourceCapCoefficient signatureEncoding *
        ((publicDistinctInstanceInputBitEncoding L).size source + 1) ^ 54 := by
  simp [FixedActualCSPRoutingResources.distinctSourceCapProgram]

end SymPlGH.Bridge
