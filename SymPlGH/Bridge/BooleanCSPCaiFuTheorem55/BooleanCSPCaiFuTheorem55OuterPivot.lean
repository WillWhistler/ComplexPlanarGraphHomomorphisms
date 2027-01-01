module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55OuterClear
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredFlipFold

/-!
# Paid initial outer pivot for Theorem 5.5

A paid right double-one row and the named left ternary parity corolla
supply the flip block. The physical operations select the original,
middle-flipped, or second-pair-flipped table in its original port order.
The selected vacuum is paid when the normalized row is appended.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Reduction.Exact
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (binaryXor)

/-- Pay any fixed right diagonal using the actual interpolation data. -/
theorem CaiFuTheorem55Resources.pay_diagonal {P : Presentation 2}
    (res : CaiFuTheorem55Resources P) (u v : P.K) :
    let Q := P.extend [] [guoWilliamsMarkedDiagonalSignature u v]
    Nonempty (StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (valueBitEncoding Q) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) :=
  let i := res.interpolation
  cai_fu_parity_diagonal_interpolation_finite_query P u v i.parity i.wire i.cap i.scale i.ratio
    i.scaleNonzero i.ratioNonzero i.ratioFourth i.parityValue i.wireValue i.capValue

/-- The rotated flip block from any unit double-one boundary. -/
theorem caiFuActualTwoPinDoubleDisequality_unitTurn {K : Type} [Field K]
    {palette : Palette K 2}
    (pair : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (gate : CaiFuEvenParityGateResource palette 2)
    (oneValue : pair.sourceValue (fun _ => 1) = 1)
    (onlyOne : ∀ word, pair.sourceValue word ≠ 0 → word = fun _ => 1)
    (v u x y : Fin 2) :
    ((caiFuActualTwoPinDoubleDisequality pair gate).rotate).sourceValue ![v,u,x,y] =
      (1 : K) * (if u ≠ x then 1 else 0) * (if y ≠ v then 1 else 0) := by
  rw [PaletteFormalBoundary.sourceValue_rotate]
  change (caiFuActualTwoPinDoubleDisequality pair gate).sourceValue (![v,u,x,y] ∘ finRotate 4) = _
  have rotated : (![v,u,x,y] ∘ finRotate 4) = ![u,x,y,v] := by
    funext port
    fin_cases port <;> rfl
  rw [rotated]
  exact caiFuActualTwoPinDoubleDisequality_table pair gate 1 oneValue onlyOne u x y v

/-- The paid right double-one row yields a literal unit flip block. -/
theorem caiFuTheorem55_paidFlipBlock (P : Presentation 2) (res : CaiFuTheorem55Resources P) :
    let Q := P.extend [] [guoWilliamsMarkedDiagonalSignature (0 : P.K) 1]
    (∃ block : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => true),
      ∀ v u x y : Fin 2, block.rotate.sourceValue ![v,u,x,y] =
        (1 : Q.K) * (if u ≠ x then 1 else 0) * (if y ≠ v then 1 else 0)) ∧
    Nonempty (StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (valueBitEncoding Q) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) := by
  let mark := guoWilliamsMarkedDiagonalSignature (0 : P.K) 1
  let qRes := res.extendRight mark
  let pair := caiFuAppendedNamedRightTable P mark
  have oneValue : pair.boundary.sourceValue (fun _ => 1) = 1 := by
    rw [pair.boundary_table]
    simp [mark, guoWilliamsMarkedDiagonalSignature]
    rfl
  have onlyOne (word : Fin 2 → Fin 2) (nonzero : pair.boundary.sourceValue word ≠ 0) :
      word = fun _ => 1 := by
    have nonzeroMark : mark.table word ≠ (0 : P.K) := fun zero =>
      nonzero ((pair.boundary_table word).trans zero)
    by_contra other
    obtain ⟨u, v, form⟩ : ∃ u v : Fin 2, word = ![u,v] :=
      ⟨word 0, word 1, by
        funext port
        fin_cases port <;> rfl⟩
    subst word
    fin_cases u <;> fin_cases v <;>
      simp [mark, guoWilliamsMarkedDiagonalSignature] at nonzeroMark other
    contradiction
  exact ⟨⟨caiFuActualTwoPinDoubleDisequality pair.boundary qRes.ternary,
    caiFuActualTwoPinDoubleDisequality_unitTurn pair.boundary qRes.ternary oneValue onlyOne⟩,
    res.pay_diagonal 0 1⟩

private theorem selected_actual_four {K : Type} [Field K] {palette : Palette K 2}
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (block : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (turn : ∀ v u x y : Fin 2, block.rotate.sourceValue ![v,u,x,y] =
      (1 : K) * (if u ≠ x then 1 else 0) * (if y ≠ v then 1 else 0))
    (raw : (Fin 4 → Fin 2) → K)
    (choice : raw = source.sourceValue ∨
      raw = caiFuFourMiddlePairFlippedTable 1 source.sourceValue ∨
      raw = caiFuFourSecondPairFlippedTable 1 source.sourceValue) :
    ∃ actual : PaletteFormalBoundary palette (fun _ : Fin 4 => false), actual.sourceValue = raw := by
  rcases choice with rfl | rfl | rfl
  · exact ⟨source, rfl⟩
  · refine ⟨caiFuActualAdjacentFlipPath 2 (by decide) [1] caps source block, ?_⟩
    funext word
    rw [caiFuActualAdjacentFlipPath_value 2 (by decide) [1] caps source block 1 turn]
    have flip : ∀ w : Fin 4 → Fin 2, binaryXor w (caiFuAdjacentPathMask 2 [1]) =
        ![w 0, caiFuPairFlipBit (w 1), caiFuPairFlipBit (w 2), w 3] := by decide
    simp only [one_pow, one_mul, flip, caiFuFourMiddlePairFlippedTable]
  · refine ⟨caiFuActualAdjacentFlipPath 2 (by decide) [2, 1] caps source block, ?_⟩
    funext word
    rw [caiFuActualAdjacentFlipPath_value 2 (by decide) [2, 1] caps source block 1 turn]
    have flip : ∀ w : Fin 4 → Fin 2, binaryXor w (caiFuAdjacentPathMask 2 [2, 1]) =
        ![w 0, caiFuPairFlipBit (w 1), w 2, caiFuPairFlipBit (w 3)] := by decide
    simp only [one_pow, one_mul, flip, caiFuFourSecondPairFlippedTable]

/-- The paid, normalized source with a nonzero outer determinant. -/
structure CaiFuTheorem55OuterPivot (P : Presentation 2) where
  presentation : Presentation 2
  resources : CaiFuTheorem55Resources presentation
  source : PaletteFormalBoundary presentation.palette (fun _ : Fin 4 => false)
  vacuum : source.sourceValue ![0,0,0,0] = 1
  even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0
  outer : caiFuFourOuterDet source.sourceValue ≠ 0
  defect : caiFuFourOuterDet source.sourceValue - caiFuFourInnerDet source.sourceValue ≠ 0
  query : StructuredFiniteQuery (planeInputBitEncoding presentation) (planeInputBitEncoding P)
    (valueBitEncoding presentation) (valueBitEncoding P) (planarHolantTarget presentation) (planarHolantTarget P)

private def outerPivotOfTable
    (P Q : Presentation 2) (res : CaiFuTheorem55Resources Q)
    (row : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false))
    (table : (Fin 4 → Fin 2) → Q.K) (read : row.sourceValue = table)
    (vacuum : table ![0,0,0,0] = 1)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → table word = 0)
    (outer : caiFuFourOuterDet table ≠ 0)
    (defect : caiFuFourOuterDet table - caiFuFourInnerDet table ≠ 0)
    (paid : StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (valueBitEncoding Q) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) :
    CaiFuTheorem55OuterPivot P := by
  subst table
  exact ⟨Q, res, row, vacuum, even, outer, defect, paid⟩

/-- Select the paid nonzero outer pivot using only the fixed low gates,
the actual cap, and the original even four-port source. -/
theorem caiFuTheorem55_paidOuterPivot
    (P : Presentation 2) (res : CaiFuTheorem55Resources P)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (vacuum : source.sourceValue ![0,0,0,0] ≠ 0)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (defect : caiFuFourOuterDet source.sourceValue - caiFuFourInnerDet source.sourceValue ≠ 0) :
    Nonempty (CaiFuTheorem55OuterPivot P) := by
  let mark := guoWilliamsMarkedDiagonalSignature (0 : P.K) 1
  let Q := P.extend [] [mark]
  let qRes := res.extendRight mark
  let lifted := source.extend [] [mark]
  have liftRead : lifted.sourceValue = source.sourceValue :=
    PaletteFormalBoundary.extend_sourceValue source [] [mark]
  obtain ⟨⟨block, turn⟩, ⟨removeMark⟩⟩ := caiFuTheorem55_paidFlipBlock P res
  obtain ⟨raw, choice, rawVacuum, normalizedVacuum, outer, normalizedDefect, normalizedEven⟩ :=
    caiFuFour_chooseNormalizedEvenOuterPivot source.sourceValue even vacuum defect
  rw [← liftRead] at choice
  obtain ⟨physical, physicalRead⟩ := selected_actual_four qRes.caps lifted block turn raw choice
  let table := caiFuFourNormalizeVacuum raw
  let sig := caiFuFourTableSignature table
  let R := Q.extend [] [sig]
  let row := caiFuAppendedFourCorolla Q table
  have scaled (word : Fin 4 → Fin 2) : physical.sourceValue word = raw ![0,0,0,0] * sig.table word := by
    rw [physicalRead]
    change raw word = raw ![0,0,0,0] * ((raw ![0,0,0,0])⁻¹ * raw word)
    rw [← mul_assoc, mul_inv_cancel₀ rawVacuum, one_mul]
  let removeRow := caiFuRightSignatureStructuredFiniteQuery Q sig physical
    (raw ![0,0,0,0]) rawVacuum scaled
  exact ⟨outerPivotOfTable P R (qRes.extendRight sig) row table (caiFuAppendedFourCorolla_value Q table)
    normalizedVacuum normalizedEven outer normalizedDefect (removeMark.comp removeRow)⟩

/-- Compose pivot selection with the full paid outer clearing. -/
theorem caiFuTheorem55_paidOuterClearOfFour
    (P : Presentation 2) (res : CaiFuTheorem55Resources P)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (vacuum : source.sourceValue ![0,0,0,0] ≠ 0)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (defect : caiFuFourOuterDet source.sourceValue - caiFuFourInnerDet source.sourceValue ≠ 0) :
    Nonempty (CaiFuTheorem55ClearedFourPort P) := by
  obtain ⟨piv⟩ := caiFuTheorem55_paidOuterPivot P res source vacuum even defect
  obtain ⟨cleared⟩ := caiFuTheorem55_paidOuterClear piv.presentation piv.resources piv.source
    piv.vacuum piv.even piv.outer piv.defect
  exact ⟨cleared.ofQuery piv.query⟩

end SymPlGH.Bridge
