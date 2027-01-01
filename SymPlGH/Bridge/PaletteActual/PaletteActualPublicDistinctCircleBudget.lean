module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctSourceCap
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceIdentityTrace
public import SymPlGH.Diagram.OrderedGadgetTraceAll
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Source-paid free-circle budget for the distinct CSP trace

The closed physical word can have a binary circle counter.  The
source-paid unary fold cap also bounds its *structural* item count,
so it supplies a valid physical marker list for the exact loop-factor
machine.  This is independent of any chosen palette-label row.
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
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}

/-- The physical prefix cap dominates the underlying
structural item budget, not just the bit length of one binary circle
counter. -/
theorem actualPaletteWordPrefixCap_structuralBudget_le
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (width initialBudget generatorBudget wordLength : ℕ) :
    initialBudget + wordLength * generatorBudget ≤
      actualPaletteWordPrefixCap palette signatureEncoding
        width initialBudget generatorBudget wordLength := by
  let B := initialBudget + wordLength * generatorBudget + 1
  let K := 2001 *
    (((2 * paletteSignatureEncodedBound palette
      signatureEncoding + 5) * 1001 + 1) ^ 3)
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hK : 1 ≤ 2 * K := by
    have hinner : 1 ≤
        (((2 * paletteSignatureEncodedBound palette
          signatureEncoding + 5) * 1001 + 1) ^ 3) :=
      Nat.one_le_pow 3 _ (by omega)
    dsimp [K]
    nlinarith
  have hpow : B ≤ B ^ 9 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hB
      (by omega : 1 ≤ 9)
  have hmul : B ^ 9 ≤ (2 * K) * B ^ 9 := by
    simpa only [one_mul] using Nat.mul_le_mul_right (B ^ 9) hK
  change initialBudget + wordLength * generatorBudget ≤
    2 * K * B ^ 9 + 1 + 2 * (width + 1)
  omega

/-- Source-paid physical marker list for the exact loop-factor
machine. Its length is the same uniform cap already printed for the
word fold; the loop-factor machine takes only the true initial
segment. -/
noncomputable def FixedActualCSPRoutingResources.distinctCircleMarkersProgram
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity)) :
    Program (PublicDistinctInstanceInput L) (List Unit)
      (publicDistinctInstanceInputBitEncoding L)
      (listBitEncoding unitBitEncoding) :=
  unaryMarkers.comp (R.distinctSourceCapProgram signatureEncoding)

/-- The circle markers program lists one marker per unit of the circle budget. -/
@[simp] theorem FixedActualCSPRoutingResources.distinctCircleMarkersProgram_length
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (source : PublicDistinctInstanceInput L) :
    ((R.distinctCircleMarkersProgram signatureEncoding).run source).length =
      (R.distinctSourceCapProgram signatureEncoding).run source := by
  simp [FixedActualCSPRoutingResources.distinctCircleMarkersProgram,
    unaryMarkers]

end SymPlGH.Bridge
