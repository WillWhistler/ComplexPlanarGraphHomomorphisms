module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55DiagonalClearing
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55OppositePaidShape

/-!
# Preserve the selected opposite shape through paid outer clearing

The paid middle/second pivot supplies a normalized actual four-port.
The two ordered triples of Lemma 5.4 then clear its outer block.
Their physical queries are composed with the pivot query, while
parity, determinant sign, and the selected inner diagonal or
anti-diagonal shape are retained at the final named right corolla.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact

noncomputable section


/-- A paid cleared four-port with the opposite determinant sign and
one of the two exact inner shapes needed by Theorem 5.5. -/
structure CaiFuTheorem55ClearedShape (P : Presentation 2) where
  cleared : CaiFuTheorem55ClearedFourPort P
  opposite : caiFuFourOuterDet cleared.source.sourceValue =
    -caiFuFourInnerDet cleared.source.sourceValue
  innerShape : CaiFuFourInnerDiagonal cleared.source.sourceValue ∨
    CaiFuFourInnerAntiDiagonal cleared.source.sourceValue

/-- Assemble a fully paid named final corolla from its exact table,
including the nonmatchgate defect forced by opposite nonzero
blocks in characteristic zero. -/
private def clearedShapeOfFinal
    (P W : Presentation 2)
    (resources : CaiFuTheorem55Resources W)
    (row : PaletteFormalBoundary W.palette (fun _ : Fin 4 => false))
    (table : (Fin 4 → Fin 2) → W.K)
    (read : row.sourceValue = table)
    (hVac : table ![0,0,0,0] = 1)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0)
    (hB : table ![0,0,1,1] = 0)
    (hC : table ![1,1,0,0] = 0)
    (hTop : table ![1,1,1,1] ≠ 0)
    (hOuter : caiFuFourOuterDet table ≠ 0)
    (hOpposite : caiFuFourOuterDet table =
      -caiFuFourInnerDet table)
    (hShape : CaiFuFourInnerDiagonal table ∨
      CaiFuFourInnerAntiDiagonal table)
    (paid : StructuredFiniteQuery (planeInputBitEncoding W)
      (planeInputBitEncoding P) (valueBitEncoding W) (valueBitEncoding P)
      (planarHolantTarget W) (planarHolantTarget P)) :
    CaiFuTheorem55ClearedShape P := by
  letI : CharZero W.K := algebraRat.charZero W.K
  have hDefect : caiFuFourOuterDet table -
      caiFuFourInnerDet table ≠ 0 := by
    intro equal
    have zero : (2 : W.K) * caiFuFourOuterDet table = 0 := by
      linear_combination hOpposite + equal
    exact (mul_ne_zero (by norm_num) hOuter) zero
  let cleared : CaiFuTheorem55ClearedFourPort P :=
    ⟨W, resources, row,
      (by rw [read]; exact hVac),
      (by intro bits hodd; rw [read]; exact heven bits hodd),
      (by rw [read]; exact hB),
      (by rw [read]; exact hC),
      (by rw [read]; exact hTop),
      (by rw [read]; exact hDefect), paid⟩
  exact ⟨cleared, (by rw [read]; exact hOpposite),
    (by rw [read]; exact hShape)⟩

/-- Carry the fixed low gates and interpolation resources through
one named pair of diagonal marks and its four-port child. -/
private def resourcesAfterTriple
    (Q : Presentation 2) (resources : CaiFuTheorem55Resources Q)
    (u v : Q.K) (child : (Fin 4 → Fin 2) → Q.K) :
    CaiFuTheorem55Resources (caiFuLemma54TriplePresentation Q u v child) :=
  ((resources.extendRight (guoWilliamsMarkedDiagonalSignature 1 u)).extendRight
    (guoWilliamsMarkedDiagonalSignature 1 v)).extendRight
    (caiFuFourTableSignature child)

/-- Pay a preceding source query without changing the final named
four-port or either of its determinant/shape certificates. -/
private def CaiFuTheorem55ClearedShape.ofQuery {P Q : Presentation 2}
    (result : CaiFuTheorem55ClearedShape Q)
    (paid : StructuredFiniteQuery (planeInputBitEncoding Q)
      (planeInputBitEncoding P) (valueBitEncoding Q) (valueBitEncoding P)
      (planarHolantTarget Q) (planarHolantTarget P)) :
    CaiFuTheorem55ClearedShape P :=
  ⟨result.cleared.ofQuery paid, result.opposite, result.innerShape⟩

/-- One zero-upper-right named four-port is cleared by one paid
three-copy chain. Keeping this source presentation abstract avoids
unfolding both successive palette extensions in one record. -/
private theorem clear_zero_upper_shape
    (Q : Presentation 2) (resources : CaiFuTheorem55Resources Q)
    (source : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false))
    (hVac : source.sourceValue ![0,0,0,0] = 1)
    (hB : source.sourceValue ![0,0,1,1] = 0)
    (hTop : source.sourceValue ![1,1,1,1] ≠ 0)
    (hEven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      source.sourceValue bits = 0)
    (hOpp : caiFuFourOuterDet source.sourceValue =
      -caiFuFourInnerDet source.sourceValue)
    (hShape : CaiFuFourInnerDiagonal source.sourceValue ∨
      CaiFuFourInnerAntiDiagonal source.sourceValue) :
    Nonempty (CaiFuTheorem55ClearedShape Q) := by
  let d := source.sourceValue ![1,1,1,1]
  let u := d⁻¹
  let v := -(2 : Q.K) * d⁻¹
  let table := caiFuLemma54TripleTable source.sourceValue u v
  let W := caiFuLemma54TriplePresentation Q u v table
  let row := caiFuLemma54TripleCorolla Q u v table
  have outerEq : caiFuFourOuterDet source.sourceValue = d := by
    simp [caiFuFourOuterDet, d, hVac, hB]
  have innerEq : caiFuFourInnerDet source.sourceValue = -d := by
    rw [outerEq] at hOpp
    exact neg_eq_iff_eq_neg.mp hOpp.symm
  obtain ⟨vac, bZero, cZero, top, opposite, outer, even, ⟨paid⟩⟩ :=
    caiFuLemma54ZeroB_paidClearedOuter Q source resources.caps
      resources.interpolation hVac hB hEven hTop innerEq
  have shape : CaiFuFourInnerDiagonal table ∨
      CaiFuFourInnerAntiDiagonal table := by
    rcases hShape with hDiag | hAnti
    · exact Or.inl (caiFuLemma54TripleTable_innerDiagonal
        source.sourceValue u v hEven hDiag)
    · exact Or.inr (caiFuLemma54TripleTable_innerAntiDiagonal
        source.sourceValue u v hEven hAnti)
  exact ⟨clearedShapeOfFinal Q W
    (resourcesAfterTriple Q resources u v table) row table
    (caiFuLemma54TripleCorolla_value Q u v table)
    vac even bZero cZero top outer opposite shape paid⟩

/-- Read a named intermediate row, clear it there, then pay its
query back to the original palette. -/
private theorem clear_zero_upper_shape_of_table
    (P Q : Presentation 2) (resources : CaiFuTheorem55Resources Q)
    (row : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false))
    (table : (Fin 4 → Fin 2) → Q.K) (read : row.sourceValue = table)
    (vacuum : table ![0,0,0,0] = 1)
    (upper : table ![0,0,1,1] = 0)
    (top : table ![1,1,1,1] ≠ 0)
    (even : ∀ bits, booleanHammingWeight bits % 2 = 1 → table bits = 0)
    (opposite : caiFuFourOuterDet table = -caiFuFourInnerDet table)
    (shape : CaiFuFourInnerDiagonal table ∨
      CaiFuFourInnerAntiDiagonal table)
    (paid : StructuredFiniteQuery (planeInputBitEncoding Q)
      (planeInputBitEncoding P) (valueBitEncoding Q) (valueBitEncoding P)
      (planarHolantTarget Q) (planarHolantTarget P)) :
    Nonempty (CaiFuTheorem55ClearedShape P) := by
  subst table
  obtain ⟨result⟩ := clear_zero_upper_shape Q resources row
    vacuum upper top even opposite shape
  exact ⟨result.ofQuery paid⟩

/-- The generic first triple and the zero-upper-right second triple
produce one final paid cleared shape. -/
private theorem paid_cleared_shape_generic
    {P : Presentation 2} (selected : CaiFuTheorem55OppositeShape P)
    (hDenom : selected.source.sourceValue ![0,0,1,1] *
      selected.source.sourceValue ![1,1,0,0] -
        2 * selected.source.sourceValue ![1,1,1,1] ≠ 0) :
    Nonempty (CaiFuTheorem55ClearedShape P) := by
  let Q := selected.presentation
  let source := selected.source
  let resources := selected.resources
  let b := source.sourceValue ![0,0,1,1]
  let c := source.sourceValue ![1,1,0,0]
  let d := source.sourceValue ![1,1,1,1]
  let u := (d - b * c)⁻¹
  let v := (b * c - 2 * d)⁻¹
  let child := caiFuLemma54TripleTable source.sourceValue u v
  let R := caiFuLemma54TriplePresentation Q u v child
  obtain ⟨childVac, childB, childTop, childOpp, _, childEven,
      ⟨firstQuery⟩⟩ :=
    caiFuLemma54Generic_paidUpperClear Q source resources.caps
      resources.interpolation selected.vacuum selected.even
      selected.outer selected.opposite hDenom
  have childShape : CaiFuFourInnerDiagonal child ∨
      CaiFuFourInnerAntiDiagonal child := by
    rcases selected.innerShape with hDiag | hAnti
    · exact Or.inl (caiFuLemma54TripleTable_innerDiagonal
        source.sourceValue u v selected.even hDiag)
    · exact Or.inr (caiFuLemma54TripleTable_innerAntiDiagonal
        source.sourceValue u v selected.even hAnti)
  exact clear_zero_upper_shape_of_table P R
    (resourcesAfterTriple Q resources u v child)
    (caiFuLemma54TripleCorolla Q u v child) child
    (caiFuLemma54TripleCorolla_value Q u v child)
    childVac childB childTop childEven childOpp childShape
    (selected.query.comp firstQuery)

/-- The `bc = 2d` first child has vacuum `-3`; the paid
normalization gives the same one-triple clearing interface. -/
private theorem paid_cleared_shape_exceptional
    {P : Presentation 2} (selected : CaiFuTheorem55OppositeShape P)
    (hbc : selected.source.sourceValue ![0,0,1,1] *
      selected.source.sourceValue ![1,1,0,0] =
        2 * selected.source.sourceValue ![1,1,1,1]) :
    Nonempty (CaiFuTheorem55ClearedShape P) := by
  let Q := selected.presentation
  let source := selected.source
  let resources := selected.resources
  let d := source.sourceValue ![1,1,1,1]
  let u := d⁻¹
  let v := -(3 : Q.K) * ((2 : Q.K) * d)⁻¹
  let raw := caiFuLemma54TripleTable source.sourceValue u v
  let child := caiFuFourNormalizeVacuum raw
  let R := caiFuLemma54TriplePresentation Q u v child
  obtain ⟨_, childVac, childB, childTop, childOpp, _, childEven,
      ⟨firstQuery⟩⟩ :=
    caiFuLemma54Exceptional_paidNormalizedUpperClear Q source
      resources.caps resources.interpolation selected.vacuum
      selected.even selected.outer selected.opposite hbc
  have childShape : CaiFuFourInnerDiagonal child ∨
      CaiFuFourInnerAntiDiagonal child := by
    rcases selected.innerShape with hDiag | hAnti
    · exact Or.inl (caiFuFourNormalizeVacuum_innerDiagonal _
        (caiFuLemma54TripleTable_innerDiagonal
          source.sourceValue u v selected.even hDiag))
    · exact Or.inr (caiFuFourNormalizeVacuum_innerAntiDiagonal _
        (caiFuLemma54TripleTable_innerAntiDiagonal
          source.sourceValue u v selected.even hAnti))
  exact clear_zero_upper_shape_of_table P R
    (resourcesAfterTriple Q resources u v child)
    (caiFuLemma54TripleCorolla Q u v child) child
    (caiFuLemma54TripleCorolla_value Q u v child)
    childVac childB childTop childEven childOpp childShape
    (selected.query.comp firstQuery)

/-- The paid Lemma 5.3 pivot followed by the two paid Lemma 5.4
triples supplies a named actual cleared four-port over the original
palette. Its outer and inner determinants remain opposite, and its
ordered inner block is diagonal or anti-diagonal. -/
theorem CaiFuTheorem55OppositeShape.paidClearedShape
    {P : Presentation 2} (selected : CaiFuTheorem55OppositeShape P) :
    Nonempty (CaiFuTheorem55ClearedShape P) := by
  by_cases hbc : selected.source.sourceValue ![0,0,1,1] *
      selected.source.sourceValue ![1,1,0,0] =
        2 * selected.source.sourceValue ![1,1,1,1]
  · exact paid_cleared_shape_exceptional selected hbc
  · exact paid_cleared_shape_generic selected (sub_ne_zero.mpr hbc)

/-- Direct paid cleared-shape consequence for the selected
opposite-determinant outer-cleared four-port. -/
theorem CaiFuTheorem55ClearedFourPort.paidClearedShape
    {P : Presentation 2} (cleared : CaiFuTheorem55ClearedFourPort P)
    (hOpposite : caiFuFourOuterDet cleared.source.sourceValue =
      -caiFuFourInnerDet cleared.source.sourceValue) :
    Nonempty (CaiFuTheorem55ClearedShape P) := by
  obtain ⟨selected⟩ := cleared.paid_opposite_shape hOpposite
  exact selected.paidClearedShape

end

end SymPlGH.Bridge
