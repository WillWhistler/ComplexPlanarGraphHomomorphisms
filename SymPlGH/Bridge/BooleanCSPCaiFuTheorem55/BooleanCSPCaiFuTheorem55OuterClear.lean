module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma54SecondStage
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55InitialQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55ZeroTopOuterAlgebra

/-!
# Paid outer clearing in Theorem 5.5

The normalized nonmatchgate with invertible outer block reaches a
diagonal outer block with nonzero top. An initial chord handles zero
top in the regular case. The remaining step is the regular chord or
the two paid triples of Lemma 5.4. Each intermediate named table
carries its original-field recovery.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Reduction.Exact

/-- The fixed low gates and actual diagonal interpolation resources
that remain available as the four-port argument adjoins right rows. -/
structure CaiFuTheorem55Resources (P : Presentation 2) where
  pin : CaiFuZeroPinResource P.palette
  binary : CaiFuEvenParityGateResource P.palette 1
  ternary : CaiFuEvenParityGateResource P.palette 2
  caps : ActualEqualityCaps P.palette
  interpolation : CaiFuLemma53InterpolationResources P

/-- The named left gates and actual interpolation gadgets lift to a
fixed right-palette extension. -/
def CaiFuTheorem55Resources.extendRight {P : Presentation 2}
    (resources : CaiFuTheorem55Resources P) (sig : SymPlGH.Statement.Signature P.K 2) :
    CaiFuTheorem55Resources (P.extend [] [sig]) where
  pin := resources.pin.extendRight [sig]
  binary := resources.binary.extendRight [sig]
  ternary := resources.ternary.extendRight [sig]
  caps := resources.caps.extendRight sig
  interpolation := resources.interpolation.extendRight P sig

private def CaiFuTheorem55Resources.extendTriple {P : Presentation 2}
    (resources : CaiFuTheorem55Resources P) (u v : P.K) (child : (Fin 4 → Fin 2) → P.K) :
    CaiFuTheorem55Resources (caiFuLemma54TriplePresentation P u v child) :=
  ((resources.extendRight (guoWilliamsMarkedDiagonalSignature 1 u)).extendRight
    (guoWilliamsMarkedDiagonalSignature 1 v)).extendRight (caiFuFourTableSignature child)

/-- An actual even four-port child with cleared outer block, together
with the paid substitution from its fixed presentation. -/
structure CaiFuTheorem55ClearedFourPort (P : Presentation 2) where
  presentation : Presentation 2
  resources : CaiFuTheorem55Resources presentation
  source : PaletteFormalBoundary presentation.palette (fun _ : Fin 4 => false)
  vacuum : source.sourceValue ![0,0,0,0] = 1
  even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0
  outerRightZero : source.sourceValue ![0,0,1,1] = 0
  outerLeftZero : source.sourceValue ![1,1,0,0] = 0
  topNonzero : source.sourceValue ![1,1,1,1] ≠ 0
  defect : caiFuFourOuterDet source.sourceValue - caiFuFourInnerDet source.sourceValue ≠ 0
  query : StructuredFiniteQuery (planeInputBitEncoding presentation) (planeInputBitEncoding P)
    (valueBitEncoding presentation) (valueBitEncoding P) (planarHolantTarget presentation) (planarHolantTarget P)

private def clearedFourPortOfTable
    (P Q : Presentation 2) (resources : CaiFuTheorem55Resources Q)
    (row : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false))
    (table : (Fin 4 → Fin 2) → Q.K) (read : row.sourceValue = table)
    (vacuum : table ![0,0,0,0] = 1)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → table word = 0)
    (upper : table ![0,0,1,1] = 0) (lower : table ![1,1,0,0] = 0)
    (top : table ![1,1,1,1] ≠ 0)
    (defect : caiFuFourOuterDet table - caiFuFourInnerDet table ≠ 0)
    (paid : StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (valueBitEncoding Q) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) :
    CaiFuTheorem55ClearedFourPort P := by
  subst table
  exact ⟨Q, resources, row, vacuum, even, upper, lower, top, defect, paid⟩

/-- Pay a predecessor query for the cleared source. -/
noncomputable def CaiFuTheorem55ClearedFourPort.ofQuery {P Q : Presentation 2}
    (result : CaiFuTheorem55ClearedFourPort Q)
    (paid : StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (valueBitEncoding Q) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) :
    CaiFuTheorem55ClearedFourPort P :=
  ⟨result.presentation, result.resources, result.source, result.vacuum, result.even,
    result.outerRightZero, result.outerLeftZero, result.topNonzero, result.defect, paid.comp result.query⟩

private theorem clear_zero_upper_opposite
    (Q : Presentation 2) (res : CaiFuTheorem55Resources Q)
    (source : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (bZero : source.sourceValue ![0,0,1,1] = 0) (topNZ : source.sourceValue ![1,1,1,1] ≠ 0)
    (opposite : caiFuFourInnerDet source.sourceValue = -(source.sourceValue ![1,1,1,1])) :
    Nonempty (CaiFuTheorem55ClearedFourPort Q) := by
  let _ : CharZero Q.K := algebraRat.charZero Q.K
  let u := (source.sourceValue ![1,1,1,1])⁻¹
  let v := -(2 : Q.K) * u
  let table := caiFuLemma54TripleTable source.sourceValue u v
  let R := caiFuLemma54TriplePresentation Q u v table
  let row := caiFuLemma54TripleCorolla Q u v table
  obtain ⟨vac, upper, lower, top, opp, outer, parity, ⟨paid⟩⟩ :=
    caiFuLemma54ZeroB_paidClearedOuter Q source res.caps res.interpolation
      vacuum bZero even topNZ opposite
  have defect : caiFuFourOuterDet table - caiFuFourInnerDet table ≠ 0 := by
    intro same
    have equal := sub_eq_zero.mp same
    have zero : (2 : Q.K) * caiFuFourOuterDet table = 0 := by linear_combination opp + equal
    exact mul_ne_zero (by norm_num) outer zero
  exact ⟨clearedFourPortOfTable Q R (res.extendTriple u v table) row table
    (caiFuLemma54TripleCorolla_value Q u v table) vac parity upper lower top defect paid⟩

private theorem clear_opposite_from_upper
    (P Q : Presentation 2) (res : CaiFuTheorem55Resources Q)
    (source : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false))
    (table : (Fin 4 → Fin 2) → Q.K) (read : source.sourceValue = table)
    (vacuum : table ![0,0,0,0] = 1) (even : ∀ word, booleanHammingWeight word % 2 = 1 → table word = 0)
    (bZero : table ![0,0,1,1] = 0) (topNZ : table ![1,1,1,1] ≠ 0)
    (opposite : caiFuFourOuterDet table = -caiFuFourInnerDet table)
    (paid : StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (valueBitEncoding Q) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) :
    Nonempty (CaiFuTheorem55ClearedFourPort P) := by
  subst table
  have outer : caiFuFourOuterDet source.sourceValue = source.sourceValue ![1,1,1,1] := by
    simp [caiFuFourOuterDet, vacuum, bZero]
  have inner : caiFuFourInnerDet source.sourceValue = -(source.sourceValue ![1,1,1,1]) := by
    rw [outer] at opposite
    exact neg_eq_iff_eq_neg.mp opposite.symm
  obtain ⟨cleared⟩ := clear_zero_upper_opposite Q res source vacuum even bZero topNZ inner
  exact ⟨cleared.ofQuery paid⟩

private theorem finish_opposite_outer_clear
    (P : Presentation 2) (res : CaiFuTheorem55Resources P)
    (u v : P.K) (child : (Fin 4 → Fin 2) → P.K)
    (vacuum : child ![0,0,0,0] = 1) (even : ∀ word, booleanHammingWeight word % 2 = 1 → child word = 0)
    (bZero : child ![0,0,1,1] = 0) (topNZ : child ![1,1,1,1] ≠ 0)
    (opposite : caiFuFourOuterDet child = -caiFuFourInnerDet child)
    (first : let Q := caiFuLemma54TriplePresentation P u v child
      Nonempty (StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
        (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P))) :
    Nonempty (CaiFuTheorem55ClearedFourPort P) := by
  obtain ⟨paid⟩ := first
  exact clear_opposite_from_upper P (caiFuLemma54TriplePresentation P u v child)
    (res.extendTriple u v child) (caiFuLemma54TripleCorolla P u v child) child
    (caiFuLemma54TripleCorolla_value P u v child) vacuum even bZero topNZ opposite paid

private theorem clear_opposite_outer
    (P : Presentation 2) (res : CaiFuTheorem55Resources P)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (outer : caiFuFourOuterDet source.sourceValue ≠ 0)
    (opposite : caiFuFourInnerDet source.sourceValue = -caiFuFourOuterDet source.sourceValue) :
    Nonempty (CaiFuTheorem55ClearedFourPort P) := by
  by_cases exceptional : source.sourceValue ![0,0,1,1] * source.sourceValue ![1,1,0,0] =
      2 * source.sourceValue ![1,1,1,1]
  · obtain ⟨_, vac, upper, top, opp, _, parity, paid⟩ :=
      caiFuLemma54Exceptional_paidNormalizedUpperClear P source res.caps res.interpolation
        vacuum even outer opposite exceptional
    exact finish_opposite_outer_clear P res _ _ _ vac parity upper top opp paid
  · obtain ⟨vac, upper, top, opp, _, parity, paid⟩ :=
      caiFuLemma54Generic_paidUpperClear P source res.caps res.interpolation
        vacuum even outer opposite (sub_ne_zero.mpr exceptional)
    exact finish_opposite_outer_clear P res _ _ _ vac parity upper top opp paid

private def normalizedChordPresentation (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false)) (z : P.K) : Presentation 2 :=
  (P.extend [] [guoWilliamsMarkedDiagonalSignature 1 z]).extend []
    [caiFuFourTableSignature (caiFuFourNormalizeVacuum (caiFuFourRegularChordChild source.sourceValue z))]

private def normalizedChordResources {P : Presentation 2} (res : CaiFuTheorem55Resources P)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false)) (z : P.K) :
    CaiFuTheorem55Resources (normalizedChordPresentation P source z) :=
  (res.extendRight (guoWilliamsMarkedDiagonalSignature 1 z)).extendRight
    (caiFuFourTableSignature (caiFuFourNormalizeVacuum (caiFuFourRegularChordChild source.sourceValue z)))

private def normalizedChordBoundary (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false)) (z : P.K) :
    PaletteFormalBoundary (normalizedChordPresentation P source z).palette (fun _ : Fin 4 => false) :=
  caiFuAppendedFourCorolla (P.extend [] [guoWilliamsMarkedDiagonalSignature 1 z])
    (caiFuFourNormalizeVacuum (caiFuFourRegularChordChild source.sourceValue z))

private theorem normalizedChordBoundary_value (P : Presentation 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false)) (z : P.K) :
    (normalizedChordBoundary P source z).sourceValue =
      caiFuFourNormalizeVacuum (caiFuFourRegularChordChild source.sourceValue z) :=
  caiFuAppendedFourCorolla_value _ _

private theorem clear_regular_outer
    (P : Presentation 2) (res : CaiFuTheorem55Resources P)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (topNZ : source.sourceValue ![1,1,1,1] ≠ 0)
    (outer : caiFuFourOuterDet source.sourceValue ≠ 0)
    (different : caiFuFourOuterDet source.sourceValue ≠ caiFuFourInnerDet source.sourceValue)
    (notOpposite : caiFuFourOuterDet source.sourceValue ≠ -caiFuFourInnerDet source.sourceValue) :
    Nonempty (CaiFuTheorem55ClearedFourPort P) := by
  let z := -(source.sourceValue ![1,1,1,1])⁻¹
  let child := caiFuFourRegularChordChild source.sourceValue z
  let normalized := caiFuFourNormalizeVacuum child
  let Q := normalizedChordPresentation P source z
  let row := normalizedChordBoundary P source z
  have table : row.sourceValue = normalized := normalizedChordBoundary_value P source z
  obtain ⟨childVac, bZero, cZero, childTop, _, childDefect, childEven⟩ :=
    caiFuFourRegularChordChild_clearsOuter source.sourceValue vacuum even topNZ outer different notOpposite
  obtain ⟨paid⟩ :=
    cai_fu_regular_chord_normalized_paid_finite_query P source res.caps res.interpolation z childVac
  have invNZ : (child ![0,0,0,0])⁻¹ ≠ 0 := inv_ne_zero childVac
  refine ⟨⟨Q, normalizedChordResources res source z, row, ?_, ?_, ?_, ?_, ?_, ?_, paid⟩⟩
  · exact (congrFun table _).trans (inv_mul_cancel₀ childVac)
  · intro word odd
    have zero : child word = 0 := childEven word odd
    exact (congrFun table word).trans (by
      change (child ![0,0,0,0])⁻¹ * child word = 0
      exact mul_eq_zero.mpr (Or.inr zero))
  · have zero : child ![0,0,1,1] = 0 := bZero
    exact (congrFun table ![0,0,1,1]).trans (by
      change (child ![0,0,0,0])⁻¹ * child ![0,0,1,1] = 0
      exact mul_eq_zero.mpr (Or.inr zero))
  · have zero : child ![1,1,0,0] = 0 := cZero
    exact (congrFun table ![1,1,0,0]).trans (by
      change (child ![0,0,0,0])⁻¹ * child ![1,1,0,0] = 0
      exact mul_eq_zero.mpr (Or.inr zero))
  · have nonzero : normalized ![1,1,1,1] ≠ 0 := mul_ne_zero invNZ childTop
    exact (congrFun table _) ▸ nonzero
  · change caiFuFourOuterDet (K := P.K) row.sourceValue - caiFuFourInnerDet (K := P.K) row.sourceValue ≠ 0
    rw [table]
    dsimp only [normalized]
    rw [caiFuFourNormalizeVacuum_outerDet, caiFuFourNormalizeVacuum_innerDet, ← mul_sub]
    exact mul_ne_zero (pow_ne_zero _ invNZ) childDefect

private theorem clearOuter_afterTop
    (P : Presentation 2) (res : CaiFuTheorem55Resources P)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (topNZ : source.sourceValue ![1,1,1,1] ≠ 0)
    (outer : caiFuFourOuterDet source.sourceValue ≠ 0)
    (defect : caiFuFourOuterDet source.sourceValue - caiFuFourInnerDet source.sourceValue ≠ 0) :
    Nonempty (CaiFuTheorem55ClearedFourPort P) := by
  by_cases opposite : caiFuFourInnerDet source.sourceValue = -caiFuFourOuterDet source.sourceValue
  · exact clear_opposite_outer P res source vacuum even outer opposite
  · have notOpposite : caiFuFourOuterDet source.sourceValue ≠ -caiFuFourInnerDet source.sourceValue := by
      intro h
      exact opposite (by rw [h, neg_neg])
    exact clear_regular_outer P res source vacuum even topNZ outer (sub_ne_zero.mp defect) notOpposite

/-- An actual normalized even four-port nonmatchgate with invertible
outer block reaches a paid outer-diagonal form. This includes the
zero-top and both opposite-determinant branches. -/
theorem caiFuTheorem55_paidOuterClear
    (P : Presentation 2) (res : CaiFuTheorem55Resources P)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (outer : caiFuFourOuterDet source.sourceValue ≠ 0)
    (defect : caiFuFourOuterDet source.sourceValue - caiFuFourInnerDet source.sourceValue ≠ 0) :
    Nonempty (CaiFuTheorem55ClearedFourPort P) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  by_cases opposite : caiFuFourInnerDet source.sourceValue = -caiFuFourOuterDet source.sourceValue
  · exact clear_opposite_outer P res source vacuum even outer opposite
  by_cases topNZ : source.sourceValue ![1,1,1,1] ≠ 0
  · have notOpposite : caiFuFourOuterDet source.sourceValue ≠ -caiFuFourInnerDet source.sourceValue := by
      intro h
      exact opposite (by rw [h, neg_neg])
    exact clear_regular_outer P res source vacuum even topNZ outer (sub_ne_zero.mp defect) notOpposite
  have topZero := not_ne_iff.mp topNZ
  have notOpposite : caiFuFourOuterDet source.sourceValue ≠ -caiFuFourInnerDet source.sourceValue := by
    intro h
    exact opposite (by rw [h, neg_neg])
  let z := caiFuFourZeroTopChordWeight source.sourceValue
  let Q := normalizedChordPresentation P source z
  let row := normalizedChordBoundary P source z
  have table := normalizedChordBoundary_value P source z
  obtain ⟨rawVac, _, _, _, _⟩ := caiFuFourZeroTopChord_nonmatchgate source.sourceValue vacuum even
    topZero outer (sub_ne_zero.mp defect) notOpposite
  obtain ⟨vac, top, childOuter, childDefect, parity⟩ := caiFuFourZeroTopChord_normalized source.sourceValue
    vacuum even topZero outer (sub_ne_zero.mp defect) notOpposite
  obtain ⟨paid⟩ :=
    cai_fu_regular_chord_normalized_paid_finite_query P source res.caps res.interpolation z rawVac
  have liftedOuter : (caiFuFourOuterDet row.sourceValue : P.K) ≠ 0 := by rw [table]; exact childOuter
  have liftedDefect : (caiFuFourOuterDet row.sourceValue : P.K) - caiFuFourInnerDet (K := P.K) row.sourceValue ≠ 0 := by
    rw [table]
    exact childDefect
  obtain ⟨result⟩ :=
    clearOuter_afterTop Q (normalizedChordResources res source z) row ((congrFun table _).trans vac)
      (fun word odd => (congrFun table word).trans (parity word odd)) ((congrFun table _) ▸ top)
      liftedOuter liftedDefect
  exact ⟨result.ofQuery paid⟩

end SymPlGH.Bridge
