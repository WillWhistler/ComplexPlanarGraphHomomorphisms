module

public import SymPlGH.Core.ProjectionProductChart
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry
public import SymPlGH.Core.UniformClassCompression
public import SymPlGH.Problem.Masked.MaskedDoubleFinePassage
public import SymPlGH.Problem.Native.NativeHostCornerMoves

/-!
# The fine host trace in the original matrix coordinates

The paid mixed fine passage has the same coefficients as the
Hilbert–Schmidt change of chart between the two orders of the
fine projections.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition Matrix
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}

abbrev Width (s : Finset (Fin q)) := Fin (Fintype.card (Fin q) / s.card)
abbrev P₁ : Fin q → Matrix (Fin q) (Fin q) ℂ := checkerboardRowProjection
abbrev Q₁ (H : Matrix (Fin q) (Fin q) ℂ) := checkerboardColumnProjection H

/-- The full left projection onto one fine row class. -/
def fineRowCorner (C : MaskedHadamardClassNumbering H S) (a : S) :
    Matrix (Fin q) (Fin q) ℂ :=
  ∑ x : Width S, P₁ (C.row.symm (x,a))

/-- The projection onto one fine column class, in the same row
coordinates as the left projections. -/
def fineColumnCorner (D : MaskedHadamardClassNumbering Hᵀ T) (b : T) :
    Matrix (Fin q) (Fin q) ℂ :=
  ∑ y : Width T, Q₁ H (D.row.symm (y,b))

/-- The square of the Hilbert–Schmidt normalization for the
two fine classes. -/
def fineHostNorm (S T : Finset (Fin q)) : ℂ :=
  (Fintype.card (Fin q) : ℂ) *
    ((Fintype.card (Width S) : ℂ)⁻¹ * (Fintype.card (Width T) : ℂ)⁻¹)
theorem singletonFourCycle_trace (hadamard : H.IsHadamard) (a' b' a b : Fin q) :
    ((checkerboardSourceCrossing H)ᵀ.map (starRingEnd ℂ)) (b',a') (a,b) =
      (Fintype.card (Fin q) : ℂ) * (P₁ a' * Q₁ H b' * P₁ a * Q₁ H b).trace := by
  have cycle : (P₁ a' * Q₁ H b' * P₁ a * Q₁ H b).trace =
      (Q₁ H b' * P₁ a * Q₁ H b * P₁ a').trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (P₁ a') (Q₁ H b' * P₁ a * Q₁ H b)
  have live : (Fintype.card (Fin q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Fintype.card_pos_iff.mpr ⟨a⟩).ne'
  rw [cycle, checkerboardFourCorners hadamard a' b b' a, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm (Q₁ H b'), checkerboardTwoCornersTrace hadamard]
  simp only [Matrix.map_apply, Matrix.transpose_apply, checkerboardSourceCrossing, Matrix.of_apply,
    checkerboardEncoderPhase_apply, starRingEnd_apply, star_mul, star_star, star_inv₀, star_natCast]
  field_simp


/-- Summing the four raw corners over the actual fibres gives
the trace of the coarsened four-corner word. -/
theorem doubleFineFourCycle_trace (C : MaskedHadamardClassNumbering H S)
    (D : MaskedHadamardClassNumbering Hᵀ T) (hadamard : H.IsHadamard)
    (out : T × S) (input : S × T) :
    ((doubleFineFourCycle C D).map (starRingEnd ℂ)) out input =
      fineHostNorm S T *
        (fineRowCorner C out.2 * fineColumnCorner D out.1 *
          fineRowCorner C input.1 * fineColumnCorner D input.2).trace := by
  rcases out with ⟨b',a'⟩
  rcases input with ⟨a,b⟩
  rw [Matrix.map_apply]
  change star (((numberedClassIncidence D.row ⊗ₖ numberedClassIncidence C.row)ᴴ *
    ((checkerboardSourceCrossing H)ᵀ * (numberedClassIncidence C.row ⊗ₖ numberedClassIncidence D.row)))
      (b',a') (a,b)) = _
  rw [uniformClassCompression_apply]
  have entry (j : Width T) (i k : Width S) (l : Width T) :
      star ((checkerboardSourceCrossing H)ᵀ
        (D.row.symm (j,b'),C.row.symm (i,a')) (C.row.symm (k,a),D.row.symm (l,b))) =
        (Fintype.card (Fin q) : ℂ) *
          (P₁ (C.row.symm (i,a')) * Q₁ H (D.row.symm (j,b')) *
            P₁ (C.row.symm (k,a)) * Q₁ H (D.row.symm (l,b))).trace :=
    singletonFourCycle_trace hadamard _ _ _ _
  have expand :
      (fineRowCorner C a' * fineColumnCorner D b' * fineRowCorner C a * fineColumnCorner D b).trace =
        ∑ i : Width S, ∑ j : Width T, ∑ k : Width S, ∑ l : Width T,
          (P₁ (C.row.symm (i,a')) * Q₁ H (D.row.symm (j,b')) *
            P₁ (C.row.symm (k,a)) * Q₁ H (D.row.symm (l,b))).trace := by
    simp only [fineRowCorner, fineColumnCorner, Matrix.mul_assoc, Matrix.sum_mul]
    simp only [Matrix.mul_sum, Matrix.trace_sum]
  simp only [star_mul, star_inv₀, star_natCast, star_sum, entry, ← Finset.mul_sum, fineHostNorm, expand]
  rw [Finset.sum_comm]
  ring

theorem sumCorners_product {F A : Type*} [Fintype F] [DecidableEq A]
    (index : Fin q ≃ F × A) (P : Fin q → Matrix (Fin q) (Fin q) ℂ)
    (product : ∀ k l, P k * P l = if k = l then P k else 0) (a b : A) :
    (∑ x : F, P (index.symm (x,a))) * (∑ y : F, P (index.symm (y,b))) =
      if a = b then ∑ x : F, P (index.symm (x,a)) else 0 := by
  simp only [Matrix.sum_mul, Matrix.mul_sum, product, index.symm.injective.eq_iff, Prod.mk.injEq]
  by_cases h : a = b
  · subst b
    simp
  · simp [h]

/-- The fine row corners are orthogonal idempotents. -/
theorem fineRowCorner_mul (C : MaskedHadamardClassNumbering H S) (a a' : S) :
    fineRowCorner C a * fineRowCorner C a' = if a = a' then fineRowCorner C a else 0 :=
  sumCorners_product C.row P₁ rowProjection_product a a'

/-- For a Hadamard matrix, the fine column corners are orthogonal idempotents. -/
theorem fineColumnCorner_mul (D : MaskedHadamardClassNumbering Hᵀ T) (hadamard : H.IsHadamard) (b b' : T) :
    fineColumnCorner D b * fineColumnCorner D b' = if b = b' then fineColumnCorner D b else 0 := by
  have live : (Fintype.card (Fin q) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨D.anchor.val⟩).ne'
  exact sumCorners_product D.row (Q₁ H) (columnProjection_product hadamard live) b b'
theorem fineRowCorner_hermitian (C : MaskedHadamardClassNumbering H S) (a : S) :
    (fineRowCorner C a)ᴴ = fineRowCorner C a := by
  unfold fineRowCorner
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro x _
  ext i j
  simp only [Matrix.conjTranspose_apply, checkerboardRowProjection_apply, apply_ite, star_one, star_zero,
    and_comm]
  split <;> simp_all

theorem fineColumnCorner_hermitian (D : MaskedHadamardClassNumbering Hᵀ T) (b : T) :
    (fineColumnCorner D b)ᴴ = fineColumnCorner D b := by
  unfold fineColumnCorner
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro y _
  ext i j
  simp only [Matrix.conjTranspose_apply, checkerboardColumnProjection_apply, star_mul, star_star,
    star_inv₀, star_natCast]
  ring


/-- For a Hadamard matrix, the fine host norm times the trace of a fine row corner multiplied by a
    fine column corner equals 1. -/
theorem fineCorners_trace (C : MaskedHadamardClassNumbering H S)
    (D : MaskedHadamardClassNumbering Hᵀ T) (hadamard : H.IsHadamard) (a : S) (b : T) :
    fineHostNorm S T * (fineRowCorner C a * fineColumnCorner D b).trace = 1 := by
  let _ : Nonempty (Fin q) := ⟨C.anchor.val⟩
  let _ : Nonempty (Width S) := ⟨C.referenceClass⟩
  let _ : Nonempty (Width T) := ⟨D.referenceClass⟩
  have qLive : (Fintype.card (Fin q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have sLive : (Fintype.card (Width S) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have tLive : (Fintype.card (Width T) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [fineRowCorner, fineColumnCorner, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
    checkerboardTwoCornersTrace hadamard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, fineHostNorm]
  field_simp

/-- The two ordered fine host charts are isometric, and the
paid four-cycle is their unitary change of coordinates. -/
theorem fineHostProductCharts {C : MaskedHadamardClassNumbering H S}
    {D : MaskedHadamardClassNumbering Hᵀ T} (F : MaskedDoubleHadamardForm C)
    (G : MaskedDoubleHadamardForm D) (hadamard : H.IsHadamard)
    (s : ℂ) (scale : star s * s = fineHostNorm S T) :
    let J := projectionProductChart s (fineColumnCorner D) (fineRowCorner C)
    let K := projectionProductChart s (fineRowCorner C) (fineColumnCorner D)
    let W := (doubleFineFourCycle C D).map (starRingEnd ℂ)
    Jᴴ * J = 1 ∧ Kᴴ * K = 1 ∧ Jᴴ * K = W ∧ J * W = K := by
  intro J K W
  have pp := fineRowCorner_mul C
  have qq := fineColumnCorner_mul D hadamard
  have hp := fineRowCorner_hermitian C
  have hq := fineColumnCorner_hermitian D
  have trace := fineCorners_trace C D hadamard
  have kIso : Kᴴ * K = 1 := projectionProductChart_isometry s _ _ hp hq pp qq
    (fun a b => by rw [scale]; exact trace a b)
  have jIso : Jᴴ * J = 1 := projectionProductChart_isometry s _ _ hq hp qq pp
    (fun b a => by (first | rw [scale, Matrix.trace_mul_comm] | (rw [scale]; dsimp only; rw [Matrix.trace_mul_comm])); exact trace a b)
  have overlap : Jᴴ * K = W := by
    ext out input
    exact (projectionProductChart_reverse_overlap s _ _ hp hq out input).trans
      (by rw [scale]; exact (doubleFineFourCycle_trace C D hadamard out input).symm)
  have wIso : Wᴴ * W = 1 := by
    have iso := (doubleFineFourCycle_blocks F G hadamard).2.1.unitary.1
    change ((doubleFineFourCycle C D).map (starRingEnd ℂ))ᴴ *
      (doubleFineFourCycle C D).map (starRingEnd ℂ) = 1
    rw [← Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl), ← Matrix.map_mul, iso]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨jIso,kIso,overlap,?_⟩
  rw [← overlap]
  exact isometry_mul_overlap_eq J K jIso kIso (by rwa [overlap])

end SymPlGH.TwoSorted
