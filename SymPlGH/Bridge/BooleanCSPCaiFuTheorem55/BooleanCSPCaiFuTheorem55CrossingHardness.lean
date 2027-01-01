module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardPaletteRouter
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55AntiDiagonalCrossing
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55CrossingBinaryLanguage
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55OuterPivot
public import SymPlGH.Statement.SignatureEncoding

/-!
# Original-palette hardness from the Theorem 5.5 crossover

Pay the diagonal that becomes the fixed hard binary, then the
actual crossing, and finally the Hadamard basis change. The fixed
CSP router handles all repeated variable occurrences in the
transformed palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Reduction.Exact

/-- An actual scaled crossover and the resources of Theorem 5.5
suffice for structured hardness in the original presentation. -/
theorem caiFuTheorem55_actualCrossing_structuredHard
    (P : Presentation 2) (res : CaiFuTheorem55Resources P)
    (crossing : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (scale : P.K) (scaleNZ : scale ≠ 0)
    (crossValue : ∀ word, crossing.sourceValue word =
      scale * (if word 0 = word 2 ∧ word 1 = word 3 then 1 else 0)) :
    CaiFuStructuredPlanarHard P := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  let D := guoWilliamsMarkedDiagonalSignature (6 : P.K) 2
  let R := P.extend [] [D]
  let _ : CharZero R.K := algebraRat.charZero R.K
  have paidCrossTable (word : Fin 4 → Fin 2) :
      (crossing.extend [] [D]).sourceValue word =
        (show R.K from scale) * (caiFuSparseCrossingSignature (K := R.K)).table word := by
    change crossing.sourceValue word = scale * caiFuSparseCrossTopTable 1 word
    rw [caiFuSparseCrossTopTable_one_crossing]
    exact crossValue word
  have hardR := caiFuHadamardAppendedPalette_originalStructuredHard_of_actualCrossing R
    (res.binary.extendRight [D]) (res.ternary.extendRight [D]) (crossing.extend [] [D])
    scale scaleNZ paidCrossTable R.signatureTableBitEncoding (caiFuTheorem55_crossingBinary_appendedLanguageHard P)
  obtain ⟨removeDiagonal⟩ := res.pay_diagonal 6 2
  exact hardR.of_finite_query removeDiagonal

/-- The cleared opposite-determinant anti-diagonal inner block
produces paid crossover hardness at its predecessor palette. -/
theorem CaiFuTheorem55ClearedFourPort.opposite_anti_diagonal_structured_hard {P : Presentation 2}
    (cleared : CaiFuTheorem55ClearedFourPort P)
    (opposite : caiFuFourOuterDet cleared.source.sourceValue = -caiFuFourInnerDet cleared.source.sourceValue)
    (anti : CaiFuFourInnerAntiDiagonal cleared.source.sourceValue) :
    CaiFuStructuredPlanarHard P := by
  let Q := cleared.presentation
  let res := cleared.resources
  let i := res.interpolation
  obtain ⟨⟨crossing, crossingValue⟩, ⟨remove⟩⟩ :=
    caiFuTheorem55_oppositeAntiDiagonal_paidCrossing Q res.caps res.ternary cleared.source
      cleared.vacuum cleared.even cleared.outerRightZero cleared.outerLeftZero cleared.topNonzero
      anti opposite i.cap i.scale i.ratio i.scaleNonzero i.ratioNonzero i.ratioFourth i.capValue
  let first := guoWilliamsMarkedDiagonalSignature (1 : Q.K) (cleared.source.sourceValue ![1,0,1,0])⁻¹
  let second := guoWilliamsMarkedDiagonalSignature (1 : Q.K) (cleared.source.sourceValue ![0,1,0,1])⁻¹
  let R := (Q.extend [] [first]).extend [] [second]
  have unitCross (word : Fin 4 → Fin 2) : (show Q.K from crossing.sourceValue word) =
      (1 : Q.K) * (if word 0 = word 2 ∧ word 1 = word 3 then 1 else 0) := by
    rw [one_mul]
    exact crossingValue word
  exact (caiFuTheorem55_actualCrossing_structuredHard R ((res.extendRight first).extendRight second)
    crossing 1 one_ne_zero unitCross).of_finite_query (cleared.query.comp remove)

end SymPlGH.Bridge
