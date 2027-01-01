module

public import SymPlGH.Core.PoweredSourceCubeFromRanges
public import SymPlGH.Core.PoweredSourceRatioBlocks

/-!
# COPY projections on the occupied power range

The rank-one block either has its vector in the occupied range
or vanishes on it. After compression the two sides retain the
same ordered probe labels and their two separate denominators.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical

variable {C X : Type} [Fintype C] [Fintype X]

local notation "n" => (Fintype.card C : ℂ)

omit [Fintype X] in
private theorem compressed_outer (J : Matrix C X ℂ) (v : C → ℂ) (s : ℂ) :
    Jᴴ * (s • vecMulVec v (star v)) * J = s • vecMulVec (Jᴴ *ᵥ v) (star (Jᴴ *ᵥ v)) := by
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose]

private theorem outer_mulVec (v w : C → ℂ) (s : ℂ) :
    (s • vecMulVec v (star v)) *ᵥ w = (s * (star v ⬝ᵥ w)) • v := by
  rw [Matrix.smul_mulVec,Matrix.vecMulVec_mulVec]
  funext x
  simp only [Pi.smul_apply,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,smul_eq_mul]
  ring

private theorem outer_keeps [DecidableEq X]
    (J : Matrix C X ℂ) (iso : Jᴴ * J = 1) (r : C → ℂ) (s : ℂ)
    (keep : (J * Jᴴ) *ᵥ r = r ∨ (J * Jᴴ) *ᵥ r = 0) (w : X → ℂ) :
    ∃ v : X → ℂ, (s • vecMulVec r (star r)) *ᵥ (J *ᵥ w) = J *ᵥ v := by
  rcases keep with inRange | orthogonal
  · refine ⟨(s * (star r ⬝ᵥ (J *ᵥ w))) • (Jᴴ *ᵥ r),?_⟩
    rw [outer_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec,inRange]
  · have zero : Jᴴ *ᵥ r = 0 := by
      have keepOne : Jᴴ *ᵥ ((J * Jᴴ) *ᵥ r) = Jᴴ *ᵥ r := by
        rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,iso,Matrix.one_mul]
      rw [orthogonal,Matrix.mulVec_zero] at keepOne
      exact keepOne.symm
    have mate : star (Jᴴ *ᵥ r) = star r ᵥ* J := by
      rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose]
    have opposite : star r ⬝ᵥ (J *ᵥ w) = 0 := by
      rw [Matrix.dotProduct_mulVec,← mate,zero,star_zero,zero_dotProduct]
    refine ⟨0,?_⟩
    rw [outer_mulVec,opposite,mul_zero,zero_smul,Matrix.mulVec_zero]

private def rawPowerProbe (v : C → C → C → ℂ) : Matrix (C×C) (C×C) ℂ :=
  Matrix.of fun y x => (n⁻¹ • vecMulVec (v y.2 x.1) (star (v y.2 x.1))) y.1 x.2

private theorem rawPowerProbe_block (v : C → C → C → ℂ) (k z : C) :
    passageBlock (rawPowerProbe v) k z = n⁻¹ • vecMulVec (v k z) (star (v k z)) := rfl

variable [DecidableEq C] [DecidableEq X] [Nonempty C]

/-- The two occupied compressions inherit the original COPY
resolutions. The right chart on the opposite shore is the
normalized image of the original bundle. -/
theorem powered_range_block_projections
    {A B D : Matrix C C ℂ} (aHadamard : A.IsHadamard) (bHadamard : B.IsHadamard)
    (J K : Matrix C X ℂ) (width : ℕ) (s : ℂ) (sReal : star s = s)
    (scale : s*s = n * (width : ℂ)) (image : K = s⁻¹ • (D * J))
    (jIso : Jᴴ * J = 1) (kIso : Kᴴ * K = 1)
    (ratio : PoweredRangeRatioSupports A B J K)
    {L R : Matrix (X×C) (C×X) ℂ} (read : PoweredRangePassageReads A B D J width L R) :
    CheckerboardBlockProjections L ∧ CheckerboardBlockProjections R := by
  let L₀ := rawPowerProbe (fun k z => poweredLeftRatio A B z k)
  let R₀ := rawPowerProbe (fun l w => poweredRightRatio A B w l)
  have left : CheckerboardBlockProjections L₀ := powered_left_ratio_block_projections aHadamard bHadamard L₀
    (rawPowerProbe_block _)
  have right : CheckerboardBlockProjections R₀ := powered_right_ratio_block_projections aHadamard bHadamard R₀
    (rawPowerProbe_block _)
  have lKeeps (k z : C) (w : X → ℂ) :
      ∃ v, passageBlock L₀ k z *ᵥ (J *ᵥ w) = J *ᵥ v := by
    rw [show passageBlock L₀ k z = n⁻¹ • vecMulVec (poweredLeftRatio A B z k)
      (star (poweredLeftRatio A B z k)) from rawPowerProbe_block _ k z]
    exact outer_keeps J jIso _ _ (ratio.left z k) w
  have rKeeps (l w : C) (v : X → ℂ) :
      ∃ u, passageBlock R₀ l w *ᵥ (K *ᵥ v) = K *ᵥ u := by
    rw [show passageBlock R₀ l w = n⁻¹ • vecMulVec (poweredRightRatio A B w l)
      (star (poweredRightRatio A B w l)) from rawPowerProbe_block _ l w]
    exact outer_keeps K kIso _ _ (ratio.right w l) v
  have sameL : restrictProbePassage J L₀ = L := by
    ext ⟨i,k⟩ ⟨z,j⟩
    have blocks : passageBlock (restrictProbePassage J L₀) k z = passageBlock L k z := by
      rw [restrictProbePassage_block,show passageBlock L₀ k z = _ from rawPowerProbe_block _ k z,
        compressed_outer,read.left]
    exact congrArg (fun W : Matrix X X ℂ => W i j) blocks
  have scalar : n⁻¹ * (s⁻¹*s⁻¹) = (n^2 * (width : ℂ))⁻¹ := by
    calc
      _ = (n * (s*s))⁻¹ := by simp only [_root_.mul_inv_rev]; ring
      _ = _ := by rw [scale]; congr 1; ring
  have sameR : restrictProbePassage K R₀ = R := by
    ext ⟨i,l⟩ ⟨w,j⟩
    let σ := poweredRightRatio A B w l
    let v := Jᴴ *ᵥ (Dᴴ *ᵥ σ)
    have column : Kᴴ *ᵥ σ = s⁻¹ • v := by
      rw [image,Matrix.conjTranspose_smul,star_inv₀,sReal,Matrix.conjTranspose_mul,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    have blocks : passageBlock (restrictProbePassage K R₀) l w = passageBlock R l w := by
      rw [restrictProbePassage_block,show passageBlock R₀ l w = _ from rawPowerProbe_block _ l w,
        compressed_outer]
      change n⁻¹ • vecMulVec (Kᴴ *ᵥ σ) (star (Kᴴ *ᵥ σ)) = _
      rw [column,read.right,star_smul,star_inv₀,sReal]
      ext x y
      simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
      change n⁻¹ * ((s⁻¹ * v x) * (s⁻¹ * star (v y))) = (n^2 * (width : ℂ))⁻¹ * (v x * star (v y))
      rw [← scalar]
      ring
    exact congrArg (fun W : Matrix X X ℂ => W i j) blocks
  have first : CheckerboardBlockProjections (restrictProbePassage J L₀) :=
    CheckerboardBlockProjections.restrictProbe left J jIso lKeeps
  have second : CheckerboardBlockProjections (restrictProbePassage K R₀) :=
    CheckerboardBlockProjections.restrictProbe right K kIso rKeeps
  rw [sameL] at first
  rw [sameR] at second
  exact ⟨first,second⟩

end SymPlGH.CopyPartition
