module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55OppositePhysicalFlip
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55AntiClearing

/-!
# Paid opposite-determinant inner-shape selection

After outer clearing, an opposite-determinant four-port has a nonzero
entry in the first inner row. A physical middle flip uses its first
pivot and yields a diagonal inner block; a physical second-pair flip
uses its second pivot and yields an anti-diagonal inner block. The
selected projective normalization is paid at every occurrence by an
actual right-signature substitution.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact

noncomputable section


/-- One actual, paid normalized shape in the opposite-determinant
branch. The right source is physical in its named presentation, and
the query removes all appended rows back to the original palette. -/
structure CaiFuTheorem55OppositeShape (P : Presentation 2) where
  presentation : Presentation 2
  resources : CaiFuTheorem55Resources presentation
  source : PaletteFormalBoundary presentation.palette (fun _ : Fin 4 => false)
  vacuum : source.sourceValue ![0,0,0,0] = 1
  even : ∀ bits, booleanHammingWeight bits % 2 = 1 → source.sourceValue bits = 0
  outer : caiFuFourOuterDet source.sourceValue ≠ 0
  opposite : caiFuFourInnerDet source.sourceValue =
    -caiFuFourOuterDet source.sourceValue
  innerShape : CaiFuFourInnerDiagonal source.sourceValue ∨
    CaiFuFourInnerAntiDiagonal source.sourceValue
  query : StructuredFiniteQuery
    (planeInputBitEncoding presentation) (planeInputBitEncoding P)
    (valueBitEncoding presentation) (valueBitEncoding P)
    (planarHolantTarget presentation) (planarHolantTarget P)

/-- Turn a literal physical mate and its checked normalized table
into a fully paid selected shape. -/
private def oppositeShapeOfPhysical
    (P Q : Presentation 2) (resources : CaiFuTheorem55Resources Q)
    (physical : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false))
    (raw : (Fin 4 → Fin 2) → Q.K)
    (read : physical.sourceValue = raw)
    (rawVac : raw ![0,0,0,0] ≠ 0)
    (normVac : (caiFuFourNormalizeVacuum raw) ![0,0,0,0] = 1)
    (normEven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      caiFuFourNormalizeVacuum raw bits = 0)
    (normOuter : caiFuFourOuterDet (caiFuFourNormalizeVacuum raw) ≠ 0)
    (normOpposite : caiFuFourInnerDet (caiFuFourNormalizeVacuum raw) =
      -caiFuFourOuterDet (caiFuFourNormalizeVacuum raw))
    (normShape : CaiFuFourInnerDiagonal (caiFuFourNormalizeVacuum raw) ∨
      CaiFuFourInnerAntiDiagonal (caiFuFourNormalizeVacuum raw))
    (paid : StructuredFiniteQuery (planeInputBitEncoding Q)
      (planeInputBitEncoding P) (valueBitEncoding Q) (valueBitEncoding P)
      (planarHolantTarget Q) (planarHolantTarget P)) :
    CaiFuTheorem55OppositeShape P := by
  let normalized := caiFuFourNormalizeVacuum raw
  let sig := caiFuFourTableSignature normalized
  let R := Q.extend [] [sig]
  let row := caiFuAppendedFourCorolla Q normalized
  have rowValue : row.sourceValue = normalized :=
    caiFuAppendedFourCorolla_value Q normalized
  have scaled : ∀ bits : Fin sig.arity → Fin 2,
      physical.sourceValue bits = raw ![0,0,0,0] * sig.table bits := by
    intro bits
    change physical.sourceValue bits =
      raw ![0,0,0,0] * ((raw ![0,0,0,0])⁻¹ * raw bits)
    rw [read]
    rw [← mul_assoc, mul_inv_cancel₀ rawVac, one_mul]
  let removeRow := caiFuRightSignatureStructuredFiniteQuery Q sig
    physical (raw ![0,0,0,0]) rawVac scaled
  exact ⟨R, resources.extendRight sig, row,
    (congrFun rowValue _).trans normVac,
    (fun bits hodd => (congrFun rowValue bits).trans (normEven bits hodd)),
    (by rw [rowValue]; exact normOuter),
    (by rw [rowValue]; exact normOpposite),
    (by rw [rowValue]; exact normShape),
    paid.comp removeRow⟩

/-- Every cleared opposite-determinant four-port supplies a paid,
physical normalized inner shape. If its second inner entry is
nonzero, the `x₂,x₄` flip yields the anti-diagonal shape; otherwise
the first entry is nonzero and the middle adjacent flip yields the
diagonal shape. No virtual mate is treated as an original label. -/
theorem caiFuTheorem55_paidOppositeShape
    (P Q : Presentation 2) (resources : CaiFuTheorem55Resources Q)
    (source : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false))
    (hVac : source.sourceValue ![0,0,0,0] = 1)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      source.sourceValue bits = 0)
    (hB : source.sourceValue ![0,0,1,1] = 0)
    (hC : source.sourceValue ![1,1,0,0] = 0)
    (hTop : source.sourceValue ![1,1,1,1] ≠ 0)
    (hOpposite : caiFuFourOuterDet source.sourceValue =
      -caiFuFourInnerDet source.sourceValue)
    (paid : StructuredFiniteQuery (planeInputBitEncoding Q)
      (planeInputBitEncoding P) (valueBitEncoding Q) (valueBitEncoding P)
      (planarHolantTarget Q) (planarHolantTarget P)) :
    Nonempty (CaiFuTheorem55OppositeShape P) := by
  let mark := guoWilliamsMarkedDiagonalSignature (0 : Q.K) 1
  let R := Q.extend [] [mark]
  let resourcesR := resources.extendRight mark
  let lifted := source.extend [] [mark]
  have liftedValue : lifted.sourceValue = source.sourceValue :=
    PaletteFormalBoundary.extend_sourceValue source [] [mark]
  obtain ⟨⟨block, turn⟩, ⟨removeMark⟩⟩ :=
    caiFuTheorem55_paidFlipBlock Q resources
  have hOuter : caiFuFourOuterDet source.sourceValue ≠ 0 := by
    have hEq : caiFuFourOuterDet source.sourceValue =
        source.sourceValue ![1,1,1,1] := by
      simp [caiFuFourOuterDet, hVac, hB, hC]
    rw [hEq]
    exact hTop
  have liftedEven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      lifted.sourceValue bits = 0 := by
    intro bits hodd
    rw [liftedValue]
    exact heven bits hodd
  have liftedB : lifted.sourceValue ![0,0,1,1] = 0 := by
    rw [liftedValue]
    exact hB
  have liftedC : lifted.sourceValue ![1,1,0,0] = 0 := by
    rw [liftedValue]
    exact hC
  have liftedOuter : caiFuFourOuterDet lifted.sourceValue ≠ 0 := by
    rw [liftedValue]
    exact hOuter
  have liftedOpposite : caiFuFourOuterDet lifted.sourceValue =
      -caiFuFourInnerDet lifted.sourceValue := by
    rw [liftedValue]
    exact hOpposite
  let paidR := paid.comp removeMark
  by_cases hBeta : source.sourceValue ![0,1,0,1] ≠ 0
  · let actual := caiFuTheorem55ActualSecondPairFlip
      resourcesR.caps lifted block
    let raw := caiFuFourSecondPairFlippedTable 1 lifted.sourceValue
    have actualValue : actual.sourceValue = raw := by
      change (caiFuTheorem55ActualSecondPairFlip
        resourcesR.caps lifted block).sourceValue = _
      exact caiFuTheorem55ActualSecondPairFlip_value
        resourcesR.caps lifted block turn
    have liftedBeta : lifted.sourceValue ![0,1,0,1] ≠ 0 := by
      rw [liftedValue]
      exact hBeta
    obtain ⟨rawVac, normVac, normOuter, normOpposite,
      normAnti, normEven⟩ :=
      caiFuFourSecondPair_normalizedOppositeAnti
        lifted.sourceValue liftedEven liftedB liftedC liftedBeta
        liftedOuter liftedOpposite
    exact ⟨oppositeShapeOfPhysical P R resourcesR actual raw
      actualValue rawVac normVac normEven normOuter normOpposite
      (Or.inr normAnti) paidR⟩
  · have hBetaZero : source.sourceValue ![0,1,0,1] = 0 :=
      not_ne_iff.mp hBeta
    have hAlpha : source.sourceValue ![0,1,1,0] ≠ 0 := by
      intro hAlphaZero
      have hInnerZero : caiFuFourInnerDet source.sourceValue = 0 := by
        simp [caiFuFourInnerDet, hAlphaZero, hBetaZero]
      apply hOuter
      rw [hOpposite, hInnerZero]
      simp
    let actual := caiFuTheorem55ActualMiddlePairFlip
      resourcesR.caps lifted block
    let raw := caiFuFourMiddlePairFlippedTable 1 lifted.sourceValue
    have actualValue : actual.sourceValue = raw := by
      change (caiFuTheorem55ActualMiddlePairFlip
        resourcesR.caps lifted block).sourceValue = _
      exact caiFuTheorem55ActualMiddlePairFlip_value
        resourcesR.caps lifted block turn
    have liftedAlpha : lifted.sourceValue ![0,1,1,0] ≠ 0 := by
      rw [liftedValue]
      exact hAlpha
    obtain ⟨rawVac, normVac, normOuter, normOpposite,
      normDiag, normEven⟩ :=
      caiFuFourMiddlePair_normalizedOppositeDiagonal
        lifted.sourceValue liftedEven liftedB liftedC liftedAlpha
        liftedOuter liftedOpposite
    exact ⟨oppositeShapeOfPhysical P R resourcesR actual raw
      actualValue rawVac normVac normEven normOuter normOpposite
      (Or.inl normDiag) paidR⟩

/-- The checked outer-clearing result supplies all source fields
required by the physical opposite-shape selector. -/
theorem CaiFuTheorem55ClearedFourPort.paid_opposite_shape
    {P : Presentation 2} (cleared : CaiFuTheorem55ClearedFourPort P)
    (hOpposite : caiFuFourOuterDet cleared.source.sourceValue =
      -caiFuFourInnerDet cleared.source.sourceValue) :
    Nonempty (CaiFuTheorem55OppositeShape P) :=
  caiFuTheorem55_paidOppositeShape P cleared.presentation
    cleared.resources cleared.source cleared.vacuum cleared.even
    cleared.outerRightZero cleared.outerLeftZero cleared.topNonzero
    hOpposite cleared.query

end

end SymPlGH.Bridge
