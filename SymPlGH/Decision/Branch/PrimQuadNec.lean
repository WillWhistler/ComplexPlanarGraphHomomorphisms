module

public import SymPlGH.Decision.Primary.Datum
public import SymPlGH.Decision.Primary.OddFactor

/-!
# Necessity of the quadratic test of Lemma 45.1

Lemma 45.1: `g_j` is required to be quadratic on its coset. The tests are necessary
at `P_h` (Section 11).
Under the moment laws, the split and finite unmarked rays, the marks `W(·, b)^{2^t}` of every
normalized moment are zero or quadratic on a coset of the odd group, on both shores
(`easyMark_normalizedMoment`). The odd field of the one-letter word of the moment is quadratic
(`exists_twoPrimaryOddWordCertificates_of_momentLaws`), and the moment is that odd field times a
function of the two-power label.
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Core TwoPrimaryMarkLift
open scoped Classical

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
  (row column : Fin q ≃ Fin m × Fin n)
  {G : Type} [CommGroup G] [Fintype G]

/-- The mark of the normalized palette at a degree. -/
noncomputable def momentMark (side : Bool) (d : ℕ) : ShoreMark D.normalizedCompletedPresentation side :=
  match side with
  | false => Fin.cast D.normalizedCompleted_leftFields_length.symm (D.degreeResidue d)
  | true => Fin.cast D.normalizedCompleted_rightFields_length.symm (D.degreeResidue d)

/-- The numbered mark table of the normalized completed presentation at the moment mark of degree
    `d` is the normalized moment of degree `d` on that side. -/
theorem numberedMarkTable_momentMark (side : Bool) (d : ℕ) (i : Fin q) :
    numberedMarkTable D.normalizedCompletedPresentation side (momentMark D side d) i =
      D.normalizedMomentAt side d i := by
  rw [SymPlGH.Decision.Primary.numberedMarkTable_eq_momentAt]
  have e : SymPlGH.Decision.Primary.momentMarkDegree D side (momentMark D side d) = d % D.period := by
    cases side <;> rfl
  rw [e]
  cases side <;> simp [TwinPhaseCompletionData.normalizedMomentAt, TwinPhaseCompletionData.degreeResidue] <;> rfl

/-- **The quadratic test of Lemma 45.1 is necessary**: the marks `W(·, b)^{2^t}` of every
normalized moment are zero or quadratic on a coset, on both shores. -/
theorem easyMark_normalizedMoment
    (positive : 0 < q) (oddPeriod : ℕ) (oddPeriodOdd : Odd oddPeriod) (t : ℕ)
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (outerRoots : ∀ i j, A i j ^ oddPeriod = 1)
    (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadC : (C.map F.complexEmbedding).IsHadamard)
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))
    (odd : Odd (Nat.card G))
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
    (parentPeriod : D.period ∣ oddPeriod * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1)
    (laws : D.MomentLaws row column oddRows oddColumns oddPeriod t)
    (wide : 1 < oddPeriod)
    (finite : ∀ (side : Bool),
      (ResidueBoundaryGadget.unmarkedRays D.normalizedCompletedPalette (fun _ : Fin 2 => side)).Finite) :
    (∀ (d : ℕ) (b : Fin n), GroupCopyEasyMark (fun a : Additive G =>
      F.complexEmbedding (D.normalizedMomentAt false d (row.symm (oddRows.symm a.toMul, b))) ^ (2 ^ t))) ∧
    (∀ (d : ℕ) (b : Fin n), GroupCopyEasyMark (fun a : Additive (G →* ℂˣ) =>
      F.complexEmbedding (D.normalizedMomentAt true d (column.symm (oddColumns.symm a.toMul, b))) ^ (2 ^ t))) := by
  obtain ⟨lift, original, fields, marks, -, -, -, -, disc, ret, gauge, -, -, -, left, right⟩ :=
    D.exists_twoPrimaryOddWordCertificates_of_momentLaws A C row column positive oddPeriod oddPeriodOdd t
      tensor outerRoots innerRoots hadC oddRows oddColumns odd read parentPeriod roots laws wide finite
  -- the moment is its odd field times a function of the two-power label
  have split : ∀ (side : Bool) (d : ℕ) (a : Fin m) (b : Fin n),
      D.normalizedMomentAt side d ((if side then column else row).symm (a, b)) =
        fields.weight side [momentMark D side d]
            (EffectiveProduct.markGrade D.normalizedCompletedPalette side [momentMark D side d]) a *
          (lift.projectedWordValue side [momentMark D side d] b *
            lift.phase side b ^ (EffectiveProduct.markGrade D.normalizedCompletedPalette side
              [momentMark D side d])) := by
    intro side d a b
    set i := (if side then column else row).symm (a, b)
    have hi : (if side then column else row) i = (a, b) := Equiv.apply_symm_apply _ _
    have e := fields.datum_eq side [momentMark D side d]
      (EffectiveProduct.markGrade D.normalizedCompletedPalette side [momentMark D side d]) i
      (Nat.ModEq.refl _)
    rw [disc side i, ret side i, hi] at e
    rw [← e, fullDatum, gauge, one_pow, mul_one, sourceWordValue, List.map_singleton, List.prod_singleton,
      numberedMarkTable_momentMark]
  refine ⟨fun d b => ?_, fun d b => ?_⟩
  · have h := groupCopyEasyMark_scale
      (SymPlGH.Decision.Primary.groupCopyEasyMark_pow (left [momentMark D false d]
        (EffectiveProduct.markGrade D.normalizedCompletedPalette false [momentMark D false d])) (2 ^ t))
      (F.complexEmbedding (lift.projectedWordValue false [momentMark D false d] b *
        lift.phase false b ^ (EffectiveProduct.markGrade D.normalizedCompletedPalette false
          [momentMark D false d])) ^ (2 ^ t))
    convert h using 2 with a
    have := split false d (oddRows.symm a.toMul) b
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    rw [this]
    erw [map_mul, mul_pow]
    exact mul_comm _ _
  · have h := groupCopyEasyMark_scale
      (SymPlGH.Decision.Primary.groupCopyEasyMark_pow (right [momentMark D true d]
        (EffectiveProduct.markGrade D.normalizedCompletedPalette true [momentMark D true d])) (2 ^ t))
      (F.complexEmbedding (lift.projectedWordValue true [momentMark D true d] b *
        lift.phase true b ^ (EffectiveProduct.markGrade D.normalizedCompletedPalette true
          [momentMark D true d])) ^ (2 ^ t))
    convert h using 2 with a
    have := split true d (oddColumns.symm a.toMul) b
    simp only [↓reduceIte] at this
    rw [this]
    erw [map_mul, mul_pow]
    exact mul_comm _ _

end SymPlGH.Decision.Branch
