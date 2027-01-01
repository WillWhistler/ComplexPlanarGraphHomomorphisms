module

public import SymPlGH.Core.Checkerboard.CheckerboardFieldCubePairing
public import SymPlGH.Core.CalibratedSourceCubeUndoubling

/-!
# Shifted verification of the source crossing on a field range

The missing ratios have zero coordinate in the field chart, so the
overlap sum can use every original left colour. Column orthogonality
and the copied right coordinate then give the prescribed target
crossing at the selected left output label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {C X : Type} [Fintype C] [DecidableEq C] [Nonempty C] [Fintype X] [DecidableEq X]

local notation "n" => (Fintype.card C : ℂ)

omit [DecidableEq C] [DecidableEq X] [Nonempty C] in
/-- A shifted pair of verification vectors has exactly the
overlap of the original ratio at its right colour. -/
theorem checkerboardFieldVerification_overlap (J : Matrix C X ℂ) (A B : Matrix C C ℂ)
    (x f c : C) (kept : (J * Jᴴ) *ᵥ poweredLeftRatio A B x f = poweredLeftRatio A B x f) :
    star (poweredRightVerification J c) ⬝ᵥ (Jᴴ *ᵥ poweredLeftRatio A B x f) =
      poweredLeftRatio A B x f c := by
  rw [fieldRightVerification_pairing,Matrix.mulVec_mulVec,kept]

/-- The shifted field chart gives the precise contraction of
the two original crossings in the carrier cube. -/
theorem checkerboardFieldSourceCube_calibration
    (J : Matrix C X ℂ) (iso : Jᴴ * J = 1)
    (A B : Matrix C C ℂ) (hA : A.IsHadamard) (hB : B.IsHadamard)
    (L R : Matrix (X × C) (C × X) ℂ)
    (leftBlock : ∀ k z,
      let v := Jᴴ *ᵥ poweredLeftRatio A B z k
      passageBlock L k z = n⁻¹ • vecMulVec v (star v))
    (rightHerm : ∀ i j, (passageBlock R i j).IsHermitian)
    (right_copy : ∀ l w, passageBlock R l w *ᵥ poweredRightVerification J w =
      if l = w then poweredRightVerification J w else 0)
    (ratioCases : ∀ z k, let r := poweredLeftRatio A B z k
      (J * Jᴴ) *ᵥ r = r ∨ (J * Jᴴ) *ᵥ r = 0)
    (x f c k l : C)
    (kept : (J * Jᴴ) *ᵥ poweredLeftRatio A B x f = poweredLeftRatio A B x f) :
    let p := Jᴴ *ᵥ poweredLeftRatio A B x f
    let u := poweredRightVerification J c
    (∑ a : C × C, checkerboardSourceCrossing A (x,c) a *
      (star u ⬝ᵥ ((passageBlock L k a.2 * passageBlock R l a.1) *ᵥ p))) =
      (star u ⬝ᵥ p) * checkerboardSourceCrossing B (f,c) (l,k) := by
  intro p u
  let ρ z := poweredLeftRatio A B z k
  let E z := Jᴴ *ᵥ ρ z
  let v w := passageBlock R l w *ᵥ p
  let scale := n⁻¹ * n⁻¹ * star (A x c) * B k c
  have first (w z : C) :
      checkerboardSourceCrossing A (x,c) (w,z) *
        (star u ⬝ᵥ ((passageBlock L k z * passageBlock R l w) *ᵥ p)) =
        scale * (A x w * (star (A z w) * (star (E z) ⬝ᵥ v w))) := by
    have read : passageBlock L k z = n⁻¹ • vecMulVec (E z) (star (E z)) := leftBlock k z
    have coefficient : star u ⬝ᵥ E z = ((J * Jᴴ) *ᵥ ρ z) c := by
      change star (poweredRightVerification J c) ⬝ᵥ (Jᴴ *ᵥ ρ z) = _
      rw [fieldRightVerification_pairing,Matrix.mulVec_mulVec]
    rw [← Matrix.mulVec_mulVec, read, fieldRatio_outer_action, dotProduct_smul, smul_eq_mul, coefficient]
    change checkerboardSourceCrossing A (x,c) (w,z) *
      ((n⁻¹ * (star (E z) ⬝ᵥ v w)) * (((J * Jᴴ) *ᵥ ρ z) c)) = _
    rcases ratioCases z k with inside | absent
    · change (J * Jᴴ) *ᵥ ρ z = ρ z at inside
      rw [inside]
      have unit := Unitary.mul_star_self_of_mem (hA.apply_mem z c)
      calc
        _ = (A z c * star (A z c)) * (scale * (A x w * (star (A z w) * (star (E z) ⬝ᵥ v w)))) := by
          simp only [checkerboardSourceCrossing,Matrix.of_apply,checkerboardEncoderPhase_apply,ρ,
            poweredLeftRatio,scale,star_mul,star_star]
          ring
        _ = _ := by rw [unit,one_mul]
    · change (J * Jᴴ) *ᵥ ρ z = 0 at absent
      have zero : E z = 0 := by
        calc
          E z = Jᴴ *ᵥ ((J * Jᴴ) *ᵥ ρ z) := by
            rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,iso,Matrix.one_mul]
          _ = _ := by rw [absent,Matrix.mulVec_zero]
      rw [zero,absent,star_zero,zero_dotProduct]
      simp only [Pi.zero_apply,mul_zero]
  have selected (w : C) : (J *ᵥ v w) w = if l = w then poweredLeftRatio A B x f w else 0 := by
    change (J *ᵥ (passageBlock R l w *ᵥ p)) w = _
    rw [← fieldRightVerification_pairing,Matrix.dotProduct_mulVec,
      ← show (passageBlock R l w)ᴴ = passageBlock R l w from rightHerm l w,
      ← Matrix.star_mulVec,right_copy]
    split_ifs
    · exact checkerboardFieldVerification_overlap J A B x f w kept
    · rw [star_zero,zero_dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [first,← Finset.mul_sum]
  have resolve (w : C) :
      (∑ z, star (A z w) * (star (E z) ⬝ᵥ v w)) = n * star (B k w) * (J *ᵥ v w) w :=
    fieldRatio_columnResolution A B hA J k w (v w)
  simp only [resolve,selected,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [checkerboardFieldVerification_overlap J A B x f c kept]
  have live : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have unitA := Unitary.mul_star_self_of_mem (hA.apply_mem x l)
  have unitB := Unitary.mul_star_self_of_mem (hB.apply_mem f c)
  calc
    _ = (n⁻¹ * n) * (A x l * star (A x l)) *
        (n⁻¹ * star (A x c) * B k c * star (B k l) * B f l) := by
      simp only [scale,poweredLeftRatio]
      ring
    _ = _ := by
      rw [inv_mul_cancel₀ live,unitA,mul_one,one_mul]
      symm
      calc
        _ = (B f c * star (B f c)) *
            (n⁻¹ * star (A x c) * B k c * star (B k l) * B f l) := by
          simp only [checkerboardSourceCrossing,Matrix.of_apply,checkerboardEncoderPhase_apply,
            poweredLeftRatio,star_mul,star_star]
          ring
        _ = _ := by rw [unitB,one_mul]

end SymPlGH.CopyPartition
