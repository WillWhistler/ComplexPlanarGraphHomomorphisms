module

public import SymPlGH.Core.PoweredSourceRatioBlocks
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality
public import SymPlGH.Core.GradedRightCarryChart

/-!
# Multiplication of consecutive ratio passages

The intermediate source cancels on the common output colour.
Summing its other two legs leaves the Hadamard column pairing.
The resulting equation keeps the order of the two charged arms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

local notation "n" => (Fintype.card I : ℂ)
local notation "μ" => (coordinateCopy (C := I))ᴴ

/-- The original componentwise product intertwines three
ratio passages with the same middle Hadamard source. -/
theorem poweredLeftRatioPassage_merge
    (A B C : Matrix I I ℂ) (bHadamard : B.IsHadamard)
    (P Q R : Matrix (I × I) (I × I) ℂ)
    (pRead : ∀ k x, passageBlock P k x =
      n⁻¹ • vecMulVec (poweredLeftRatio A B x k) (star (poweredLeftRatio A B x k)))
    (qRead : ∀ z k, passageBlock Q z k =
      n⁻¹ • vecMulVec (poweredLeftRatio B C k z) (star (poweredLeftRatio B C k z)))
    (rRead : ∀ z x, passageBlock R z x =
      n⁻¹ • vecMulVec (poweredLeftRatio A C x z) (star (poweredLeftRatio A C x z))) :
    R * ((1 : Matrix I I ℂ) ⊗ₖ μ) = (μ ⊗ₖ (1 : Matrix I I ℂ)) * successiveCarrierPassage P Q := by
  apply (matrixCarrierNaturality_iff_block (successiveCarrierPassage P Q) R μ).mpr
  intro z x
  ext i ⟨u,v⟩
  have merge (j : I) : μ j (u,v) = if u = j ∧ v = j then 1 else 0 := by
    simp [coordinateCopy]
  have left : (passageBlock R z x * μ) i (u,v) =
      if u = v then passageBlock R z x i u else 0 := by
    rw [Matrix.mul_apply]
    by_cases same : u = v
    · subst v
      simp only [merge, and_self, mul_ite, mul_zero, mul_one,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · rw [ite_eq_right same]
      apply Finset.sum_eq_zero
      intro j _
      rw [merge, ite_eq_right (fun h => same (h.1.trans h.2.symm)), mul_zero]
  have right :
      (μ * passageBlock (successiveCarrierPassage P Q) z x) i (u,v) =
        ∑ k, passageBlock P k x i u * passageBlock Q z k i v := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (i,i)]
    · simp [coordinateCopy, passageBlock_successiveCarrierPassage, Matrix.sum_apply]
    · intro p _ off
      simp [coordinateCopy, off]
    · simp
  have inner : (∑ k, star (B k u) * B k v) = if u = v then n else 0 := by
    have h := congrArg (fun M : Matrix I I ℂ => M u v) bHadamard.conjTranspose_mul
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, mul_ite, mul_one, mul_zero] using h
  let pay := n⁻¹ * n⁻¹
  let off := (star (A x i) * C z i) * (A x u * star (C z v))
  have term (k : I) :
      passageBlock P k x i u * passageBlock Q z k i v =
        (pay * off) * (star (B k u) * B k v) := by
    rw [pRead, qRead]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      poweredLeftRatio, Pi.star_apply, star_mul, star_star]
    calc
      _ = ((pay * off) * (star (B k u) * B k v)) * (B k i * star (B k i)) := by
        dsimp only [pay, off]
        ring
      _ = _ := by rw [Unitary.mul_star_self_of_mem (bHadamard.apply_mem k i), mul_one]
  rw [left, right]
  simp only [term, ← Finset.mul_sum, inner]
  by_cases same : u = v
  · subst v
    rw [ite_eq_left rfl, ite_eq_left rfl, rRead]
    have live : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have scale : pay * n = n⁻¹ := by
      dsimp only [pay]
      rw [mul_assoc, inv_mul_cancel₀ live, mul_one]
    rw [mul_right_comm, scale]
    simp only [off, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, poweredLeftRatio,
      Pi.star_apply, star_mul, star_star]
    ring
  · simp [same]

end SymPlGH.CopyPartition
