module

public import SymPlGH.Problem.ChargedSectionPairingRatios
public import SymPlGH.Problem.Native.NativePowerRays
public import SymPlGH.Problem.UniformOrthogonalHadamardBlowup
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedSwapTensor
public import SymPlGH.Core.ComplexGramEquality
public import SymPlGH.Core.DiagonalScalarConeConstantModulus

/-!
# Powered Hadamard classes from the native raw frame

The unmarked two-path measures the Gram of the powered table.
The diagonal of the same-direction four-cycle square counts
the actual proportional class. Both reads use the original
period-valid bundles and only the ordered binary raw frame.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

set_option Elab.async false in
private theorem poweredRowClasses_of_finiteRawType
    (embed : P.field.K →+* ℂ) (qPositive : 0 < q)
    (period power : ℕ) (wide : 2 ≤ period)
    (left : R.leftOrder ∣ period) (right : R.rightOrder ∣ period)
    (root : ∀ i j, P.block i j ^ period = 1)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) :
    let H : Matrix (Fin q) (Fin q) ℂ := fun i j => embed (P.block i j ^ power)
    (∀ i j, ‖H i j‖ = 1) ∧
    (∀ i j, ¬ FlatRowsProportional H i j → complexRowPairing H i j = 0) ∧
    ∀ i j, Nat.card {v // FlatRowsProportional H i v} = Nat.card {v // FlatRowsProportional H j v} := by
  intro H
  have periodPos : 0 < period := (by omega)
  let table (i j : Fin q) := P.block i j ^ power
  let S := unmarkedResiduePalette P.field table period period periodPos periodPos
  have powers : (ResidueBoundaryGadget.rays S (fun _ : Fin 2 => false)).Finite :=
    ResidueBoundaryGadget.unmarkedPower_rays_finite R power period periodPos
      (left.trans (dvd_mul_right _ _)) (right.trans (dvd_mul_right _ _)) finite
  have poweredRoot (i j : Fin q) : embed (table i j) ^ period = 1 := by
    rw [← map_pow]
    change embed ((P.block i j ^ power) ^ period) = 1
    rw [pow_right_comm,root,one_pow,map_one]
  let T : Matrix (Fin q) (Fin q) ℂ := fun i j => complexRowPairing H i j
  let K := matrixSquaredModulus T
  have tests := weightedKernel_and_cycleSquare_torsionRatios S embed period wide (dvd_refl _) (dvd_refl _)
    poweredRoot [] (Nat.ModEq.refl 0) (fun k _ => k.elim0) (fun _ => 1) 1 one_ne_zero
    (fun _ => by simp [gradedProductTable_apply]; exact embed.map_one) powers
  let W : Matrix (Fin q) (Fin q) ℂ := fun i j => ∑ k, (1 : ℂ) * (H i k * star (H j k))
  change HasTorsionRatios (fun ij : Fin q × Fin q => W ij.1 ij.2) ∧
    HasTorsionRatios (fun ij : Fin q × Fin q => (matrixSquaredModulus W * matrixSquaredModulus W) ij.1 ij.2) at tests
  have pairing : W = T := by
    funext i j
    simp only [W,T,complexRowPairing,one_mul]
  rw [pairing] at tests
  have first : HasTorsionRatios (fun ij : Fin q × Fin q => T ij.1 ij.2) := tests.1
  have second : HasTorsionRatios (fun ij : Fin q × Fin q => (K * K) ij.1 ij.2) := tests.2
  have unit (i j : Fin q) : ‖H i j‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (poweredRoot i j) periodPos.ne'
  have diag (i : Fin q) : T i i = q := by
    simp only [T,complexRowPairing,unitPhase_mul_star _ (unit _ _),Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have qLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr qPositive.ne'
  have sameOfLive (i j : Fin q) (live : T i j ≠ 0) : FlatRowsProportional H i j := by
    have diagLive : T i i ≠ 0 := (diag i).symm ▸ qLive
    have equal := complex_norm_eq_of_ratio_finiteOrder _ _ diagLive (first (i,j) (i,i) live diagLive)
    have modulus : ‖T i j‖ = (q : ℝ) := by rw [equal,diag,Complex.norm_natCast]
    have pairingNorm : ‖∑ k, star (H j k) * H i k‖ = (q : ℝ) := by
      simpa only [T,complexRowPairing,mul_comm] using modulus
    have mass (a : Fin q) : (∑ k, ‖H a k‖ ^ 2) = (q : ℝ) := by simp [unit]
    exact complexCoordinateRows_proportional_of_maximalGram
      (H j) (H i) (q : ℝ) (Nat.cast_pos.mpr qPositive) (mass j) (mass i) pairingNorm
  have liveOfSame (i j : Fin q) (same : FlatRowsProportional H i j) : T i j ≠ 0 := by
    obtain ⟨phase,live,read⟩ := same
    have cell : T i j = phase * T j j := by
      simp only [T,complexRowPairing,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [read k,mul_assoc]
    rw [cell,diag]
    exact mul_ne_zero live qLive
  have gram (i j : Fin q) : K i j = if FlatRowsProportional H i j then (q : ℝ)^2 else 0 := by
    by_cases same : FlatRowsProportional H i j
    · have diagLive : T i i ≠ 0 := (diag i).symm ▸ qLive
      have equal := complex_norm_eq_of_ratio_finiteOrder _ _ diagLive
        (first (i,j) (i,i) (liveOfSame i j same) diagLive)
      rw [ite_eq_left same]
      change ‖T i j‖ ^ 2 = _
      rw [equal,diag,Complex.norm_natCast]
    · have zero : T i j = 0 := Classical.byContradiction (fun h => same (sameOfLive i j h))
      rw [ite_eq_right same]
      change ‖T i j‖ ^ 2 = _
      rw [zero,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  let count (i : Fin q) := Nat.card {j // FlatRowsProportional H i j}
  have squareDiag (i : Fin q) : (K*K) i i = (count i : ℝ) * ((q : ℝ)^2 * (q : ℝ)^2) := by
    rw [Matrix.mul_apply]
    have each (j : Fin q) : K i j * K j i =
        if FlatRowsProportional H i j then ((q : ℝ)^2 * (q : ℝ)^2) else 0 := by
      rw [gram,gram]
      by_cases same : FlatRowsProportional H i j
      · have flip : FlatRowsProportional H j i := (proportionalRowsSetoid H).symm same
        simp only [ite_eq_left same,ite_eq_left flip]
      · simp only [ite_eq_right same,zero_mul]
    simp_rw [each]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => FlatRowsProportional H i j)]
    have inside (j : {j // FlatRowsProportional H i j}) :
        (if FlatRowsProportional H i j.val then ((q : ℝ)^2 * (q : ℝ)^2) else 0) = _ :=
      ite_eq_left j.property
    have outside (j : {j // ¬ FlatRowsProportional H i j}) :
        (if FlatRowsProportional H i j.val then ((q : ℝ)^2 * (q : ℝ)^2) else 0) = 0 :=
      ite_eq_right j.property
    simp only [inside,outside,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_zero,add_zero,count,Nat.card_eq_fintype_card]
  have squarePos (i : Fin q) : 0 < (K*K) i i := by
    have inhabited : Nonempty {j // FlatRowsProportional H i j} :=
      ⟨⟨i,(proportionalRowsSetoid H).refl i⟩⟩
    rw [squareDiag]
    exact mul_pos (Nat.cast_pos.mpr (Nat.card_pos (α := {j // FlatRowsProportional H i j})))
      (mul_pos (pow_pos (Nat.cast_pos.mpr qPositive) _) (pow_pos (Nat.cast_pos.mpr qPositive) _))
  refine ⟨unit,fun i j h => Classical.byContradiction (fun live => h (sameOfLive i j live)),?_⟩
  intro i j
  have eq := (second (i,i) (j,j) (squarePos i).ne' (squarePos j).ne').norm_eq_one
  change ‖(K*K) i i / (K*K) j j‖ = 1 at eq
  rw [norm_div,Real.norm_of_nonneg (squarePos i).le,Real.norm_of_nonneg (squarePos j).le,
    div_eq_one_iff_eq (squarePos j).ne',squareDiag,squareDiag] at eq
  exact_mod_cast mul_right_cancel₀ (show ((q : ℝ)^2 * (q : ℝ)^2) ≠ 0 by positivity) eq

/-- The two actual oriented raw frames supply both exact powered
class charts, without a nonhardness oracle for the local block. -/
theorem exists_poweredHadamardBlowup_of_finiteRawType
    (embed : P.field.K →+* ℂ) (qPositive : 0 < q)
    (period power : ℕ) (wide : 2 ≤ period)
    (left : R.leftOrder ∣ period) (right : R.rightOrder ∣ period)
    (root : ∀ i j, P.block i j ^ period = 1)
    (finite : ∀ side : Bool, (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => side)).Finite) :
    ∃ B : HadamardBlowup (fun i j => embed (P.block i j ^ power)),
      Function.Surjective B.rowClass := by
  have rows := poweredRowClasses_of_finiteRawType R embed qPositive period power wide left right root (finite false)
  have mirror := ResidueBoundaryGadget.finite_rays_transpose R (fun _ : Fin 2 => true)
    (fun _ => false) (fun _ => rfl) (finite true)
  have cols := poweredRowClasses_of_finiteRawType R.transpose embed qPositive period power wide right left
    (fun i j => root j i) mirror
  let A : Matrix (Fin q) (Fin q) ℂ := fun i j => embed (P.block i j ^ power)
  change (∀ i j, ‖A i j‖ = 1) ∧ _ at rows
  change (∀ i j, ‖Aᵀ i j‖ = 1) ∧ _ at cols
  exact exists_hadamardBlowup_of_orthogonal_classes A qPositive rows.1 rows.2.1 cols.2.1 fun i j => by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact cols.2.2 i j

end SymPlGH.TwoSorted
