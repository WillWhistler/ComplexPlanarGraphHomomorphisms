module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55RotatePaired
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityDiagonalInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePairSquareResources

/-!
# The nonsingular paired transfer in Cai–Fu Theorem 5.5 Case 2

When both inner diagonal entries are nonzero, one chord cancels the
crossed entries. If an inner diagonal entry vanishes, rotate first
and use the regular outer-clearing chord. After the final rotation
the active block is nonsingular because its determinant is the
chord weight times the difference of the original determinant squares.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Reduction.Exact

variable {K : Type} [Field K]

private theorem chord_rotate_paired
    (table : (Fin 4 → Fin 2) → K) (z : K) (zNZ : z ≠ 0)
    (vacuum : table ![0,0,0,0] = 1)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → table word = 0)
    (defect : caiFuFourOuterDet table ^ 2 ≠ caiFuFourInnerDet table ^ 2)
    (outerAbove : table ![0,0,1,1] + z * table ![0,0,1,1] * table ![1,1,1,1] = 0)
    (outerBelow : table ![1,1,0,0] + z * table ![1,1,1,1] * table ![1,1,0,0] = 0)
    (innerAbove : table ![0,1,0,1] * table ![1,0,0,1] +
      z * table ![0,1,1,0] * table ![0,1,0,1] = 0)
    (innerBelow : table ![1,0,0,1] * table ![1,0,1,0] +
      z * table ![1,0,1,0] * table ![0,1,1,0] = 0) :
    let child := caiFuFourRegularChordChild table z
    CaiFuFourPairedOnly (caiFuFourRotateOneTable child) ∧
      (caiFuFourOuterBlock (caiFuFourRotateOneTable child)).det ≠ 0 := by
  let child := caiFuFourRegularChordChild table z
  obtain ⟨_, upper, lower, _⟩ := caiFuFourRegularChordChild_outerEntries table z vacuum even
  obtain ⟨_, middleUpper, middleLower, _⟩ := caiFuFourRegularChordChild_innerEntries table z even
  have hb : child ![0,0,1,1] = 0 := upper.trans outerAbove
  have hc : child ![1,1,0,0] = 0 := lower.trans outerBelow
  have hβ : child ![0,1,0,1] = 0 := middleUpper.trans innerAbove
  have hγ : child ![1,0,1,0] = 0 := middleLower.trans innerBelow
  refine ⟨caiFuFourRotateOne_pairedOnly child (caiFuFourRegularChordChild_even table z even) hb hc ⟨hβ, hγ⟩,
    ?_⟩
  have determinant : (caiFuFourOuterBlock (caiFuFourRotateOneTable child)).det =
      caiFuFourOuterDet child - caiFuFourInnerDet child := by
    rw [caiFuFourRotateOne_outerBlock, Matrix.det_fin_two_of]
    simp [caiFuFourOuterDet, caiFuFourInnerDet, hb, hc, hβ, hγ]
  change (caiFuFourOuterBlock (caiFuFourRotateOneTable child)).det ≠ 0
  rw [determinant, caiFuFourRegularChordChild_outerDet table z vacuum even,
    caiFuFourRegularChordChild_innerDet table z even, ← mul_sub]
  exact mul_ne_zero zNZ (sub_ne_zero.mpr defect)

/-- Select the orientation and chord weight for the regular
cleared-outer case of Theorem 5.5. The selected transfer is supported
only on paired ports and its active two-by-two block is invertible. -/
theorem caiFuTheorem55RegularCase2_exists_chord
    (table : (Fin 4 → Fin 2) → K)
    (vacuum : table ![0,0,0,0] = 1)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → table word = 0)
    (bZero : table ![0,0,1,1] = 0) (cZero : table ![1,1,0,0] = 0)
    (topNZ : table ![1,1,1,1] ≠ 0)
    (defect : caiFuFourOuterDet table ^ 2 ≠ caiFuFourInnerDet table ^ 2) :
    ∃ (turn : Bool) (z : K), z ≠ 0 ∧
      let parent := if turn then caiFuFourRotateOneTable table else table
      let paired := caiFuFourRotateOneTable (caiFuFourRegularChordChild parent z)
      CaiFuFourPairedOnly paired ∧ (caiFuFourOuterBlock paired).det ≠ 0 := by
  let α := table ![0,1,1,0]
  let δ := table ![1,0,0,1]
  let d := table ![1,1,1,1]
  by_cases both : α ≠ 0 ∧ δ ≠ 0
  · let z := -(δ / α)
    have hweight : z ≠ 0 := neg_ne_zero.mpr (div_ne_zero both.2 both.1)
    have cancel : δ + z * α = 0 := by
      dsimp only [z]
      rw [neg_mul, div_mul_cancel₀ _ both.1, add_neg_cancel]
    refine ⟨false, z, hweight, ?_⟩
    exact chord_rotate_paired table z hweight vacuum even defect
      (by simp [bZero]) (by simp [cZero])
      (calc
        _ = table ![0,1,0,1] * (δ + z * α) := by dsimp [δ, α]; ring
        _ = 0 := by rw [cancel, mul_zero])
      (calc
        _ = table ![1,0,1,0] * (δ + z * α) := by dsimp [δ, α]; ring
        _ = 0 := by rw [cancel, mul_zero])
  · let rotated := caiFuFourRotateOneTable table
    let z := -d⁻¹
    have hweight : z ≠ 0 := neg_ne_zero.mpr (inv_ne_zero topNZ)
    have vanish : α * δ = 0 := by
      by_contra nonzero
      exact both ⟨fun zero => nonzero (by rw [zero, zero_mul]),
        fun zero => nonzero (by rw [zero, mul_zero])⟩
    have rotatedVacuum : rotated ![0,0,0,0] = 1 := vacuum
    have rotatedEven (word : Fin 4 → Fin 2) (odd : booleanHammingWeight word % 2 = 1) :
        rotated word = 0 := by
      have weight : ∀ w : Fin 4 → Fin 2, booleanHammingWeight ![w 1,w 2,w 3,w 0] =
          booleanHammingWeight w := by decide
      exact even _ (by first | rw [weight, odd] | (rw [weight]; dsimp only; rw [odd]))
    have rotatedTop : rotated ![1,1,1,1] = d := rfl
    have rotAbove : rotated ![0,0,1,1] = α := rfl
    have rotBelow : rotated ![1,1,0,0] = δ := rfl
    have firstInner : rotated ![0,1,1,0] = 0 := cZero
    have lastInner : rotated ![1,0,0,1] = 0 := bZero
    have rotCross₁ : rotated ![0,1,0,1] = table ![1,0,1,0] := rfl
    have rotCross₂ : rotated ![1,0,1,0] = table ![0,1,0,1] := rfl
    have outer : caiFuFourOuterDet rotated = caiFuFourOuterDet table := by
      simp [caiFuFourOuterDet, rotatedVacuum, rotatedTop, rotAbove, rotBelow,
        bZero, cZero, vacuum, vanish, d]
    have inner : caiFuFourInnerDet rotated = caiFuFourInnerDet table := by
      simp [caiFuFourInnerDet, firstInner, lastInner, rotCross₁, rotCross₂]
      change -(table ![1,0,1,0] * table ![0,1,0,1]) =
        α * δ - table ![0,1,0,1] * table ![1,0,1,0]
      rw [vanish]
      ring
    have cancel : 1 + z * d = 0 := by
      dsimp only [z]
      rw [neg_mul, inv_mul_cancel₀ topNZ, add_neg_cancel]
    refine ⟨true, z, hweight, ?_⟩
    exact chord_rotate_paired rotated z hweight rotatedVacuum rotatedEven
      (by rwa [outer, inner])
      (calc
        _ = α * (1 + z * d) := by rw [rotAbove, rotatedTop]; ring
        _ = 0 := by rw [cancel, mul_zero])
      (calc
        _ = δ * (1 + z * d) := by rw [rotBelow, rotatedTop]; ring
        _ = 0 := by rw [cancel, mul_zero])
      (by simp [firstInner, lastInner]) (by simp [firstInner, lastInner])

/-- The same regular branch gives an actual paired four-port
boundary in the marked extension. The non-fourth-root diagonal
pays the chosen chord label in the original palette. -/
theorem caiFuTheorem55RegularCase2_paidPaired
    (P : Presentation 2)
    (caps : ActualEqualityCaps P.palette)
    (leftParity : CaiFuEvenParityGateResource P.palette 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (bZero : source.sourceValue ![0,0,1,1] = 0) (cZero : source.sourceValue ![1,1,0,0] = 0)
    (topNZ : source.sourceValue ![1,1,1,1] ≠ 0)
    (defect : caiFuFourOuterDet source.sourceValue ^ 2 ≠ caiFuFourInnerDet source.sourceValue ^ 2)
    (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (scale ratio : P.K) (scaleNZ : scale ≠ 0) (ratioNZ : ratio ≠ 0) (notRoot : ratio ^ 4 ≠ 1)
    (capValue : ∀ x y : Fin 2, cap.sourceValue ![x,y] =
      if x = y then (if x = 0 then scale else scale * ratio) else 0) :
    ∃ z : P.K,
      let Q := caiFuMarkedRightDiagonalPresentation P 1 z
      ∃ paired : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false),
        CaiFuFourPairedOnly paired.sourceValue ∧ (caiFuFourOuterBlock paired.sourceValue).det ≠ 0 ∧
        Nonempty (StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
          (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) := by
  obtain ⟨turn, z, _, supported, nonsingular⟩ :=
    caiFuTheorem55RegularCase2_exists_chord source.sourceValue vacuum even bZero cZero topNZ defect
  let parent := if turn then caiFuFourRotateOne source else source
  have parentTable : parent.sourceValue = if turn then caiFuFourRotateOneTable source.sourceValue else
      source.sourceValue := by
    cases turn
    · rfl
    · exact funext (caiFuFourRotateOne_value source)
  let child := caiFuFourRegularChordFromMarked caps parent z
  let paired := caiFuFourRotateOne child
  have table : paired.sourceValue =
      caiFuFourRotateOneTable (caiFuFourRegularChordChild
        (if turn then caiFuFourRotateOneTable source.sourceValue else source.sourceValue) z) := by
    dsimp only [paired, child]
    rw [funext (caiFuFourRotateOne_value _), funext (caiFuFourRegularChordFromMarked_value caps parent z), parentTable]
  refine ⟨z, paired, ?_, ?_, ?_⟩
  · change CaiFuFourPairedOnly (K := P.K) paired.sourceValue
    rw [table]
    exact supported
  · change (caiFuFourOuterBlock (K := P.K) paired.sourceValue).det ≠ 0
    rw [table]
    exact nonsingular
  · have wireValue (x y : Fin 2) : (caps.cap false).sourceValue ![x,y] = if x = y then 1 else 0 := by
      simpa using congrFun (caps.value false) ![x,y]
    exact cai_fu_parity_diagonal_interpolation_finite_query P 1 z leftParity.boundary (caps.cap false) cap
      scale ratio scaleNZ ratioNZ notRoot leftParity.actual_ternary_table wireValue capValue

end SymPlGH.Bridge
