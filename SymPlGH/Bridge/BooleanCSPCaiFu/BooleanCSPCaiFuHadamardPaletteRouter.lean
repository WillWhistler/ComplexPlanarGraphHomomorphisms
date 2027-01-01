module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardScaledSwap
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardPaidCrossingCopy
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSparseCrossRightPaletteSeeds

/-!
# The fixed CSP router in the Hadamard crossing palette

The two original named parity rows and one paid appended crossing
supply a projective one-strand copy and a unit rectangular swap in
the transformed palette. Every transformed right label is a literal
corolla mark, so the checked fixed-gadget compiler prints its scaled
seed at polynomial TM2 cost. Its scalar is paid per constraint label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Diagram SymPlGH.Diagram.OrderedGadget
open SymPlGH.Reduction.Exact

variable {F : Type} [Field F] [CharZero F]

/-- Any checked hard CSP language with fixed physical routing gives a
structured planar hard source. The source and target field encodings
are bridged by the presentation's exact value codec. -/
theorem FixedActualCSPRoutingResources.structuredHard_of_checkedCSP
    (P : Presentation 2)
    {L : WeightedLanguage P.K 2}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))
    (hard : CheckedRawCSPStructuredTuringHard P L) :
    CaiFuStructuredPlanarHard P := by
  intro problem
  obtain ⟨outer⟩ := hard problem
  let physical :=
    (R.publicRepeatedTotalStructuredFiniteQuery P
      signatureEncoding).postprocessSource
        (presentation_value_encoding_adapters P).toCoordinatesProgram
  have hphysical : StructuredFiniteQuery
      (CSP.RawInstance.checkedComplexityBitEncoding
        L.toIndexedArityFamily)
      (planeInputBitEncoding P)
      P.bitEncoding (valueBitEncoding P)
      (checkedRawCSPPartition L)
      (planarHolantTarget P) := by
    simpa only [checkedRawCSPBitEncoding_eq_checkedComplexity,
      ValueEncodingAdapters.toCoordinatesProgram, id_eq] using physical
  exact ⟨outer.compOfOracleOutputSize hphysical []
    (planarHolantTarget_polynomialOutputSize P)⟩

/-- The transformed palette, after adding one fixed literal crossing,
has a complete costed CSP routing resource for all its own right
labels. The finite projective mark scale remains explicit per label;
the physical crossing weight itself is exactly one. -/
theorem caiFuHadamardAppendedPalette_scaledRouting
    (original : Palette F 2)
    (eqTwo : CaiFuEvenParityGateResource original 1)
    (parityThree : CaiFuEvenParityGateResource original 2) :
    let transformed := Holographic.palette
      (caiFuHadamardMatrix (F := F))
      (original.extend [] [caiFuSparseCrossingSignature (K := F)])
    ∃ units : (label : Fin
        (languageOfList transformed.right).signatureCount) → Fˣ,
      ∃ R : FixedActualCSPRoutingResources transformed
        (scaledWeightedLanguage
          (languageOfList transformed.right) units),
        ∀ x y, R.weight x y = 1 := by
  let transformed := Holographic.palette
    (caiFuHadamardMatrix (F := F))
    (original.extend [] [caiFuSparseCrossingSignature (K := F)])
  let one := caiFuHadamardAppendedCrossingCopy
    original eqTwo parityThree
  have hswapUnit : weightedSwapMatrix (fun _ _ => (1 : F)) ∈
      actualRectangularValues transformed 2 2 := by
    exact caiFuHadamardAppendedCrossing_unitSwap original eqTwo
  let copied := caiFuRightPaletteCopiedMarks one 1 hswapUnit
  let units : (label : Fin
      (languageOfList transformed.right).signatureCount) → Fˣ :=
    fun label => (copied label).scalar
  let seed : FixedActualCSPSeedResources transformed
      (scaledWeightedLanguage
        (languageOfList transformed.right) units) :=
    FixedActualCSPSeedResources.ofScaledCopiedMarks transformed
      (languageOfList transformed.right) copied
  let extra := [caiFuSparseCrossingSignature (K := F)]
  let eqTwo' : CaiFuEvenParityGateResource
      (original.extend [] extra) 1 := eqTwo.extendRight extra
  let crossing := caiFuHadamardAppendedCrossing original
  let leftEq := caiFuHadamardNamedBinaryEquality eqTwo'
  let swap : ActualPaletteFixedWidthOperator transformed 2 :=
    ⟨(caiFuScaledAllRightFourToRectangular crossing leftEq).gadget,
      caiFuScaledAllRightFourToRectangular_actual crossing leftEq⟩
  have hcross (bits : Fin 4 → Fin 2) :
      crossing.sourceValue bits =
        if bits 0 = bits 2 ∧ bits 1 = bits 3 then
          (4 : F)⁻¹ else 0 :=
    caiFuHadamardAppendedCrossing_value original bits
  have heq : leftEq.sourceValue =
      fun bits : Fin 2 → Fin 2 =>
        if bits 0 = bits 1 then (2 : F) else 0 := by
    funext bits
    exact caiFuHadamardNamedBinaryEquality_value eqTwo' bits
  have hswap : swap.val.operatorMatrix =
      weightedSwapMatrix (fun _ _ => (1 : F)) := by
    change (caiFuScaledAllRightFourToRectangular crossing leftEq).gadget.rectangularOperatorMatrix = _
    rw [caiFuScaledAllRightFourToRectangular_swapMatrix
      crossing leftEq (4 : F)⁻¹ 2 hcross heq]
    have hscalar : (4 : F)⁻¹ * (2 : F) ^ 2 = 1 := by
      norm_num
    simp only [hscalar]
  let R := FixedActualCSPRoutingResources.ofExactSeedAndConstantSwap
    transformed (scaledWeightedLanguage
      (languageOfList transformed.right) units)
    seed 1 swap hswap
  exact ⟨units, R, fun _ _ => rfl⟩

/-- A hard checked CSP source for the literal transformed right
language routes through the projective copied marks and the unit
crossing. Every finite label scale is corrected at paid TM2 cost,
including repeated variables and nullary constraints. -/
theorem caiFuHadamardAppendedPalette_structuredHard
    (P : Presentation 2)
    [CharZero P.K]
    (eqTwo : CaiFuEvenParityGateResource P.palette 1)
    (parityThree : CaiFuEvenParityGateResource P.palette 2)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))
    (hard : CheckedRawCSPStructuredTuringHard
      (Holographic.presentation
        (P.extend [] [caiFuSparseCrossingSignature])
        (caiFuHadamardMatrix (F := P.K)))
      (languageOfList
        (Holographic.palette (caiFuHadamardMatrix (F := P.K))
          (P.palette.extend [] [caiFuSparseCrossingSignature])).right)) :
    CaiFuStructuredPlanarHard
      (Holographic.presentation
        (P.extend [] [caiFuSparseCrossingSignature])
        (caiFuHadamardMatrix (F := P.K))) := by
  let T := Holographic.presentation
    (P.extend [] [caiFuSparseCrossingSignature])
    (caiFuHadamardMatrix (F := P.K))
  let L := languageOfList
    (Holographic.palette (caiFuHadamardMatrix (F := P.K))
      (P.palette.extend [] [caiFuSparseCrossingSignature])).right
  obtain ⟨units, R, _⟩ :=
    caiFuHadamardAppendedPalette_scaledRouting
      P.palette eqTwo parityThree
  have hscaled : CheckedRawCSPStructuredTuringHard T
      (scaledWeightedLanguage L units) := by
    change CheckedRawCSPStructuredTuringHard T
      (L.scaleByLabel (fun label => (units label : P.K)))
    apply checkedRawCSPStructuredTuringHard_tablewiseScaled_of_source
      T L (fun label => (units label : P.K))
    · intro label
      exact Units.ne_zero (units label)
    · exact hard
  exact R.structuredHard_of_checkedCSP T signatureEncoding hscaled

/-- A hard transformed-language CSP source routes to the original
palette whenever the original palette realizes a nonzero scaled
literal crossing. This consumer has no sparse-sign or source-shape
condition. The appended crossing is eliminated by one paid planar
query, and the Hadamard basis change is value preserving. -/
theorem caiFuHadamardAppendedPalette_originalStructuredHard_of_actualCrossing
    (P : Presentation 2)
    [CharZero P.K]
    (eqTwo : CaiFuEvenParityGateResource P.palette 1)
    (parityThree : CaiFuEvenParityGateResource P.palette 2)
    (crossing : PaletteFormalBoundary P.palette
      (fun _ : Fin 4 => false))
    (scale : P.K) (scaleNonzero : scale ≠ 0)
    (crossingValue : ∀ word : Fin 4 → Fin 2,
      crossing.sourceValue word =
        scale * (caiFuSparseCrossingSignature (K := P.K)).table word)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))
    (hard : CheckedRawCSPStructuredTuringHard
      (Holographic.presentation
        (P.extend [] [caiFuSparseCrossingSignature])
        (caiFuHadamardMatrix (F := P.K)))
      (languageOfList
        (Holographic.palette (caiFuHadamardMatrix (F := P.K))
          (P.palette.extend [] [caiFuSparseCrossingSignature])).right)) :
    CaiFuStructuredPlanarHard P := by
  exact (caiFuHadamardAppendedPalette_structuredHard
    P eqTwo parityThree signatureEncoding hard).of_finite_query
      (caiFuHadamardActualScaledCrossingOriginalFiniteQuery
        P crossing scale scaleNonzero crossingValue)

end SymPlGH.Bridge
