module

public import SymPlGH.Core.PoweredSourceRatioBlocks

/-!
# Restrict an original power passage by its ratio supports

The occupied projection either retains the ratio vector or
annihilates it. Its normalized rank-one block therefore preserves
the occupied chart and has the same two COPY resolutions there.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype X] [DecidableEq X]

/-- Restrict the original left ratios entirely inside their
selected isometric range. -/
theorem powered_left_ratio_restriction
    {A B : Matrix I I ℂ} (aHadamard : A.IsHadamard) (bHadamard : B.IsHadamard)
    (P : Matrix (I × I) (I × I) ℂ) (U : Matrix I X ℂ) (iso : Uᴴ * U = 1)
    (read : ∀ z x, passageBlock P z x = (Fintype.card I : ℂ)⁻¹ •
      vecMulVec (poweredLeftRatio A B x z) (star (poweredLeftRatio A B x z)))
    (range : ∀ z x,
      let v := poweredLeftRatio A B x z
      (U * Uᴴ) *ᵥ v = v ∨ (U * Uᴴ) *ᵥ v = 0) :
    let L := restrictProbePassage U P
    CheckerboardBlockProjections L ∧
    ∀ z x, passageBlock P z x * U = U * passageBlock L z x := by
  intro L
  have blocks : CheckerboardBlockProjections P := powered_left_ratio_block_projections aHadamard bHadamard P read
  have keeps (z x : I) (w : X → ℂ) : ∃ w', passageBlock P z x *ᵥ (U *ᵥ w) = U *ᵥ w' := by
    let v := poweredLeftRatio A B x z
    let m := (Fintype.card I : ℂ)⁻¹ * (star v ⬝ᵥ (U *ᵥ w))
    have action : passageBlock P z x *ᵥ (U *ᵥ w) = m • v := by
      rw [read, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
      funext j
      simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, m, v]
      ring
    rcases range z x with full | absent
    · exact ⟨m • (Uᴴ *ᵥ v), by rw [action, Matrix.mulVec_smul, Matrix.mulVec_mulVec, full]⟩
    · have zero : Uᴴ *ᵥ v = 0 := by
        calc
          _ = Uᴴ *ᵥ ((U * Uᴴ) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, iso, Matrix.one_mul]
          _ = _ := by rw [absent, Matrix.mulVec_zero]
      have mate : star (Uᴴ *ᵥ v) = star v ᵥ* U := by
        rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose]
      have pairing : star v ⬝ᵥ (U *ᵥ w) = 0 := by
        rw [Matrix.dotProduct_mulVec, ← mate, zero, star_zero, zero_dotProduct]
      refine ⟨0,?_⟩
      rw [action]
      dsimp only [m]
      rw [pairing, mul_zero, zero_smul, Matrix.mulVec_zero]
  exact ⟨blocks.restrictProbe U iso keeps, restrictProbePassage_block_slide U iso P keeps⟩

end SymPlGH.CopyPartition
