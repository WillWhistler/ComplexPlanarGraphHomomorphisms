module

public import SymPlGH.Problem.ClassDiamondValue
public import SymPlGH.Problem.Native.NativeNeutralDiamondCaps
public import SymPlGH.Problem.ChargedSectionPairingRatios
public import SymPlGH.Core.DiagonalScalarConeConstantModulus

/-!
# Local class Gram saturation from a native diamond

The original powered four-cycle is the indicator chord. The
opposite diamond reads the sum of the squared restricted row
pairings before any local Hadamard chart is chosen.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

/-- Empty marking of the original powered-column four-cycle,
with the same two endpoints and all four bundle occurrences. -/
def nativePoweredColumnCycle (power period : ℕ) (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period) :
    NativeNeutralReturn P R true :=
  let legal := poweredColumnCycle_residue R power period positive leftPeriod rightPeriod
  { Private := PoweredColumnCyclePrivate
    Edges := _
    privateFinite := inferInstance
    edgeFinite := inferInstance
    graph := poweredColumnCycle power period
    typed := poweredColumnCycleTyped power period
    planar := poweredColumnCycle_planarEdgeGadget power period
    left := fun _ => []
    right := fun _ => []
    neutral := legal.1
    legal := legal.2 }

/-- At the existing opposite diamond the two paths use the same
physical column class, before taking the norm square. -/
theorem nativeClassDiamond_embed_restrictedPairings
    {W : Type} [Fintype W]
    (H : Matrix (Fin q) (Fin q) ℂ) (read : ∀ i x, P.field.complexEmbedding (P.block x i) = H i x)
    (power period : ℕ) (positive : 0 < period)
    (roots : ∀ i x, H i x ^ period = 1)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (classOf : Fin q → W)
    (proportional : ∀ x y, classOf x = classOf y →
      ∃ u : ℂ, u ∈ unitary ℂ ∧ ∀ i, H i y ^ power = u * H i x ^ power)
    (orthogonal : ∀ x y, classOf x ≠ classOf y → poweredColumnPairing H power x y = 0)
    (i j : Fin q) :
    let g := nativePoweredColumnCycle R power period positive leftPeriod rightPeriod
    let diamond := g.oppositeDiamond period positive leftPeriod rightPeriod
    P.field.complexEmbedding (diamond.table i j) =
      Complex.ofReal ((q : ℝ)^2 * (∑ w, ‖classRowPairing H classOf w i j‖^2)) := by
  intro g diamond
  let : Fintype diamond.Private := diamond.privateFinite
  let : Fintype diamond.Edges := diamond.edgeFinite
  let A : Matrix (Fin q) (Fin q) P.field.K := fun i x => P.block x i
  let chord : Matrix (Fin q) (Fin q) P.field.K := fun x y =>
    (poweredColumnCycleTyped power period).privateMarkedPhysicalSum A (fun _ _ => 1) (.inr x) (.inr y)
  have chordRead (x y : Fin q) : P.field.complexEmbedding (chord x y) =
      if classOf x = classOf y then (q : ℂ)^2 else 0 := by
    simpa only [Fintype.card_fin] using poweredColumnCycle_embed_eq_classIndicator
      P.field.complexEmbedding A H read power period positive roots classOf proportional orthogonal x y
  have marks : ShoreTyped.privateMarkWeight P diamond.left diamond.right =
      Sum.elim (fun _ _ => 1) (fun _ _ => 1) := by
    funext v c
    rcases v with u | v <;> rcases c with a | b <;> rfl
  change P.field.complexEmbedding (diamond.typed.privateMarkedPhysicalSum A
    (ShoreTyped.privateMarkWeight P diamond.left diamond.right) (.inl i) (.inl j)) = _
  rw [marks]
  refine (congrArg P.field.complexEmbedding
    ((poweredColumnCycleTyped power period).oppositeDiamond_privateMarkedPhysicalSum period A
      (fun _ _ => 1) i j)).trans ?_
  change P.field.complexEmbedding (oppositeDiamondFieldKernel period A chord i j) = _
  rw [classDiamondFieldKernel_embed_pairings P.field.complexEmbedding A chord H read
    period positive roots classOf ((q : ℂ)^2) chordRead]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_sum]
  apply congrArg ((q : ℂ)^2 * ·)
  apply Finset.sum_congr rfl
  intro w _
  rw [Complex.star_def,Complex.mul_conj']

set_option Elab.async false in
/-- If the original class diamond has finite binary rays, every
restricted pairing is maximal on a live entry of that diamond,
and all restricted pairings vanish at a zero entry. -/
theorem restrictedPairings_saturated_of_finiteRawType
    {W : Type} [Fintype W] [Nonempty W]
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (read : ∀ i x, P.field.complexEmbedding (P.block x i) = H i x)
    (power period : ℕ) (positive : 0 < period) (roots : ∀ i x, H i x ^ period = 1)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (classOf : Fin q → W) (width : ℕ) (widthPositive : 0 < width)
    (sizes : ∀ w, Nat.card {x // classOf x = w} = width)
    (proportional : ∀ x y, classOf x = classOf y →
      ∃ u : ℂ, u ∈ unitary ℂ ∧ ∀ i, H i y ^ power = u * H i x ^ power)
    (orthogonal : ∀ x y, classOf x ≠ classOf y → poweredColumnPairing H power x y = 0)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => true)).Finite) :
    ∀ i j : Fin q, (∀ w, classRowPairing H classOf w i j = 0) ∨
      ∀ w, ‖classRowPairing H classOf w i j‖ = (width : ℝ) := by
  let g := nativePoweredColumnCycle R power period positive leftPeriod rightPeriod
  let diamond := g.oppositeDiamond period positive leftPeriod rightPeriod
  let pins (ij : Fin q × Fin q) : Fin 2 → Fin q ⊕ Fin q := ![.inr ij.1,.inr ij.2]
  let M (i j : Fin q) : ℝ := ∑ w, ‖classRowPairing H classOf w i j‖^2
  let φ := P.field.complexEmbedding
  have table (i j : Fin q) : φ (diamond.table i j) = Complex.ofReal ((q : ℝ)^2 * M i j) :=
    nativeClassDiamond_embed_restrictedPairings R H read power period positive roots leftPeriod rightPeriod
      classOf proportional orthogonal i j
  have raw := diamond.asOrderedBoundary.hasTorsionRatios_of_finite_binary finite pins
  have torsion : HasTorsionRatios (fun ij : Fin q × Fin q => diamond.table ij.1 ij.2) := by
    have readPins (ij : Fin q × Fin q) : diamond.asOrderedBoundary.tensor (pins ij) = diamond.table ij.1 ij.2 :=
      diamond.asOrderedBoundary_tensor ij.1 ij.2
    change HasTorsionRatios (fun ij : Fin q × Fin q => diamond.asOrderedBoundary.tensor (pins ij)) at raw
    simp only [readPins] at raw
    exact raw
  let part (w : W) := Finset.univ.filter (fun x => classOf x = w)
  have size (w : W) : (part w).card = width := by
    rw [← sizes w,Nat.card_eq_fintype_card]
    exact (Fintype.card_ofFinset (p := {x | classOf x = w}) (part w) (fun x => Finset.mem_filter_univ x)).symm
  have bound (w : W) (i j : Fin q) : ‖classRowPairing H classOf w i j‖ ≤ (width : ℝ) := by
    change ‖∑ x ∈ part w, H i x * star (H j x)‖ ≤ _
    refine (norm_sum_le _ _).trans_eq ?_
    have unit (x y : Fin q) : ‖H x y‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (roots x y) positive.ne'
    simp only [norm_mul,norm_star,unit,mul_one,Finset.sum_const,nsmul_eq_mul,size]
  have self (w : W) (i : Fin q) : classRowPairing H classOf w i i = (width : ℂ) := by
    change (∑ x ∈ part w, H i x * star (H i x)) = _
    simp only [Unitary.mul_star_self_of_mem (hadamard.apply_mem _ _),Finset.sum_const,
      nsmul_eq_mul,mul_one,size]
  have diagonal (i : Fin q) : M i i = ∑ _ : W, (width : ℝ)^2 := by
    simp only [M,self,Complex.norm_natCast]
  have nonnegative (i j : Fin q) : 0 ≤ M i j := Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro i j
  by_cases zero : M i j = 0
  · left
    intro w
    have sqZero := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg ‖classRowPairing H classOf a i j‖)).mp
      zero w (Finset.mem_univ w)
    apply norm_eq_zero.mp
    by_contra live
    exact pow_ne_zero _ live sqZero
  · right
    have scalePos : 0 < (q : ℝ)^2 := pow_pos (Nat.cast_pos.mpr i.isLt.pos) _
    have live i j (mass : 0 < M i j) : φ (diamond.table i j) ≠ 0 := by
      rw [table]
      exact Complex.ofReal_ne_zero.mpr (mul_pos scalePos mass).ne'
    have selfLive : 0 < M i i := by
      rw [diagonal]
      exact Finset.sum_pos (fun _ _ => pow_pos (Nat.cast_pos.mpr widthPositive) _)
        Finset.univ_nonempty
    have atBoth := embedded_norm_eq_of_ratio_finiteOrder φ (diamond.table i j) (diamond.table i i)
      (live i i selfLive) (torsion (i,j) (i,i)
        ((map_ne_zero φ).mp (live i j (lt_of_le_of_ne (nonnegative i j) (Ne.symm zero))))
        ((map_ne_zero φ).mp (live i i selfLive)))
    rw [table,table,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg scalePos.le (nonnegative i j)),
      Real.norm_of_nonneg (mul_nonneg scalePos.le (nonnegative i i))] at atBoth
    have summed : M i j = ∑ _ : W, (width : ℝ)^2 :=
      (mul_left_cancel₀ scalePos.ne' atBoth).trans (diagonal i)
    intro w
    have squares := (Finset.sum_eq_sum_iff_of_le (fun a _ =>
      pow_le_pow_left₀ (norm_nonneg _) (bound a i j) 2)).mp summed w (Finset.mem_univ w)
    exact (sq_eq_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp squares

end SymPlGH.TwoSorted
