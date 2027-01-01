module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderConjugationSquare
public import SymPlGH.Core.MixedProbeCablePoint

/-!
# Undouble a source cube on matched verification vectors

The matrix-host cube is based at the first source on both cuts.
A rank-one test and its matched row and column leave a nonzero
overlap. The calibrated overlap reads the second source before
that common factor is cancelled.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {C X : Type*} [Fintype C] [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private theorem rankOne_rightAction
    (A B : Matrix X X ℂ) (u v w : X → ℂ) :
    (A * vecMulVec u (star v) * B) *ᵥ w =
      (star v ⬝ᵥ (B *ᵥ w)) • (A *ᵥ u) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec, Matrix.mulVec_smul]
  funext j
  simp [Pi.smul_apply, smul_eq_mul, mul_comm]

omit [DecidableEq X] in
private theorem twoCableBlocks_onRankOne
    (L R : Matrix (X × C) (C × X) ℂ) (a b c d : C) (u v w : X → ℂ) :
    mixedProbeBlock L L a b (mixedProbeBlock R R c d (vecMulVec u (star v))) *ᵥ w =
      ∑ k : C × C, (star v ⬝ᵥ ((passageBlock R k.2 d * passageBlock L k.1 b) *ᵥ w)) •
        ((passageBlock L k.1 a * passageBlock R k.2 c) *ᵥ u) := by
  simp only [mixedProbeBlock_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have order :
      passageBlock L i a * (passageBlock R j c * vecMulVec u (star v) * passageBlock R j d) *
        passageBlock L i b =
      (passageBlock L i a * passageBlock R j c) * vecMulVec u (star v) *
        (passageBlock R j d * passageBlock L i b) := by
    simp only [Matrix.mul_assoc]
  rw [order, rankOne_rightAction]

/-- A source-preserving cube on the matrix host supplies a
source-changing cube on the carrier when the original overlap
tests read the prescribed target source. The left input used for a
calibration can be chosen separately for each matched output pair. -/
theorem checkerboardSourceCube_of_shiftedCalibratedHost
    (L R : Matrix (X × C) (C × X) ℂ) (S T : Matrix (C × C) (C × C) ℂ)
    (hermR : ∀ i j, (passageBlock R i j).IsHermitian)
    (tested : ∀ f c : C, ∃ f₀ : C, ∃ p q : X → ℂ,
      (∀ k, passageBlock L k f₀ *ᵥ p = if k = f then p else 0) ∧
      (∀ k, passageBlock R k c *ᵥ q = if k = c then q else 0) ∧
      star q ⬝ᵥ p ≠ 0 ∧
      (∀ k l, (∑ a : C × C, S (f₀,c) a *
        (star q ⬝ᵥ ((passageBlock L k a.2 * passageBlock R l a.1) *ᵥ p))) =
        (star q ⬝ᵥ p) * T (f,c) (l,k)))
    (host :
      successiveCablePassage (mixedProbePassage L L) (mixedProbePassage R R) *
        (S ⊗ₖ (1 : Matrix (X × X) (X × X) ℂ)) =
      ((1 : Matrix (X × X) (X × X) ℂ) ⊗ₖ S) *
        successiveCablePassage (mixedProbePassage R R) (mixedProbePassage L L)) :
    successiveCablePassage L R * (S ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage R L := by
  apply (checkerboardSourceCube_iff_blocks L R S T).2
  intro f c y x
  obtain ⟨f₀,p,q,lMatch,rMatch,nonzero,calibration⟩ := tested f c
  apply Matrix.mulVec_injective
  funext u
  let Z := vecMulVec u (star q)
  let overlap := star q ⬝ᵥ p
  have hostBlocks := (checkerboardSourceCube_iff_blocks (mixedProbePassage L L)
    (mixedProbePassage R R) S S).mp host f₀ c y x
  have onHost := congrArg (fun M : Matrix (X × X) (X × X) ℂ => M *ᵥ entries Z) hostBlocks
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    mixedProbePassage_block_mulVec] at onHost
  have onMatrix :
      (∑ a : C × C, S a (y,x) • mixedProbeBlock L L a.1 f₀ (mixedProbeBlock R R a.2 c Z)) =
      ∑ a : C × C, S (f₀,c) a • mixedProbeBlock R R y a.1 (mixedProbeBlock L L x a.2 Z) := by
    ext i j
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply, entries] using
      congrFun onHost (i,j)
  have onVector := congrArg (fun M : Matrix X X ℂ => M *ᵥ p) onMatrix
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Z, twoCableBlocks_onRankOne] at onVector
  have pick (k l : C) : (star q ⬝ᵥ ((passageBlock R l c * passageBlock L k f₀) *ᵥ p)) =
      if k = f ∧ l = c then overlap else 0 := by
    rw [← Matrix.mulVec_mulVec, lMatch]
    by_cases kf : k = f
    · rw [ite_eq_left kf, Matrix.dotProduct_mulVec, ← show (passageBlock R l c)ᴴ =
        passageBlock R l c from hermR l c, ← Matrix.star_mulVec, rMatch]
      by_cases lc : l = c <;> simp [overlap, kf, lc]
    · simp [kf]
  have left (a : C × C) :
      (∑ k : C × C, (star q ⬝ᵥ ((passageBlock R k.2 c * passageBlock L k.1 f₀) *ᵥ p)) •
        ((passageBlock L k.1 a.1 * passageBlock R k.2 a.2) *ᵥ u)) =
      overlap • ((passageBlock L f a.1 * passageBlock R c a.2) *ᵥ u) := by
    simp only [pick]
    rw [Finset.sum_eq_single (f,c)]
    · simp only [ite_true, and_self]
    · rintro ⟨k,l⟩ _ off
      have differ : ¬(k = f ∧ l = c) := fun h => off (Prod.ext h.1 h.2)
      simp [differ]
    · simp
  have interchange :
      (∑ a : C × C, S (f₀,c) a • ∑ k : C × C,
        (star q ⬝ᵥ ((passageBlock L k.2 a.2 * passageBlock R k.1 a.1) *ᵥ p)) •
          ((passageBlock R k.1 y * passageBlock L k.2 x) *ᵥ u)) =
      overlap • ∑ k : C × C, T (f,c) k • ((passageBlock R k.1 y * passageBlock L k.2 x) *ᵥ u) := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_smul, calibration]
  rw [interchange] at onVector
  simp only [left] at onVector
  have pullScalar :
      (∑ a : C × C, S a (y,x) • overlap • ((passageBlock L f a.1 * passageBlock R c a.2) *ᵥ u)) =
      overlap • ∑ a : C × C, S a (y,x) • ((passageBlock L f a.1 * passageBlock R c a.2) *ᵥ u) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [smul_smul, smul_smul, mul_comm (S a (y,x))]
  rw [pullScalar] at onVector
  have equal := (smul_right_injective (M := X → ℂ) nonzero) onVector
  simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec] using equal

/-- A source-preserving cube on the matrix host supplies a
source-changing cube on the carrier when the original overlap
tests use the same left source and target labels. -/
theorem checkerboardSourceCube_of_calibratedHost
    (L R : Matrix (X × C) (C × X) ℂ) (S T : Matrix (C × C) (C × C) ℂ)
    (p q : C → X → ℂ)
    (lMatch : ∀ f k, passageBlock L k f *ᵥ p f = if k = f then p f else 0)
    (rMatch : ∀ c k, passageBlock R k c *ᵥ q c = if k = c then q c else 0)
    (hermR : ∀ i j, (passageBlock R i j).IsHermitian)
    (nonzero : ∀ f c, star (q c) ⬝ᵥ p f ≠ 0)
    (calibration : ∀ f c k l,
      (∑ a : C × C, S (f,c) a *
        (star (q c) ⬝ᵥ ((passageBlock L k a.2 * passageBlock R l a.1) *ᵥ p f))) =
        (star (q c) ⬝ᵥ p f) * T (f,c) (l,k))
    (host :
      successiveCablePassage (mixedProbePassage L L) (mixedProbePassage R R) *
        (S ⊗ₖ (1 : Matrix (X × X) (X × X) ℂ)) =
      ((1 : Matrix (X × X) (X × X) ℂ) ⊗ₖ S) *
        successiveCablePassage (mixedProbePassage R R) (mixedProbePassage L L)) :
    successiveCablePassage L R * (S ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage R L :=
  checkerboardSourceCube_of_shiftedCalibratedHost L R S T hermR
    (fun f c => ⟨f, p f, q c, lMatch f, rMatch c, nonzero f c, calibration f c⟩) host

end SymPlGH.CopyPartition
