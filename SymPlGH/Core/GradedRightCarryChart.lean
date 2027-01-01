module

public import SymPlGH.Core.BalancedCarrierMultiplication
public import SymPlGH.Core.CopyExchangeProjection
public import SymPlGH.Core.ProbeCompressionFaithful
public import SymPlGH.Core.SupportedCarrierWordPassage
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Core.Checkerboard.CheckerboardMixedPassageBlocks

/-!
# The balanced chart of a right carry

The coarse and fine class labels meet exactly at the fine class's
coarse parent. Coordinate multiplication preserves the original
phased fine line there. Its inverse uses the conjugate of that
line's one transition phase.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Kronecker Classical

variable {I J C : Type*}

/-- The occupied columns of a phased class chart on the original
physical states. -/
def phasedClassChart [DecidableEq C] (label : I → C) (width : ℕ) (phase : I → ℂ) : Matrix I C ℂ :=
  Matrix.of fun x c =>
    if label x = c then (balancedCopyScale width)⁻¹ * phase x else 0

/-- Each class column has norm one and different class columns
have disjoint support. -/
theorem phasedClassChart_isometry [Fintype I] [DecidableEq C]
    (label : I → C) (width : ℕ) (positive : 0 < width)
    (count : ∀ c, (Finset.univ.filter fun x => label x = c).card = width)
    (phase : I → ℂ) (unit : ∀ x, star (phase x) * phase x = 1) :
    (phasedClassChart label width phase)ᴴ * phasedClassChart label width phase = 1 := by
  let s := balancedCopyScale width
  have real : star s = s := balancedCopyScale_star width
  have square : s⁻¹ * s⁻¹ = (width : ℂ)⁻¹ := by
    rw [← mul_inv, balancedCopyScale_sq width]
  ext c d
  rw [Matrix.mul_apply]
  by_cases same : c = d
  · subst d
    have term (x : I) :
        star (phasedClassChart label width phase x c) * phasedClassChart label width phase x c =
          if label x = c then (width : ℂ)⁻¹ else 0 := by
      by_cases inClass : label x = c
      · simp only [phasedClassChart, Matrix.of_apply, inClass, ite_true, star_mul, star_inv₀]
        change (star (phase x) * (star s)⁻¹) * (s⁻¹ * phase x) = _
        rw [real]
        calc
          _ = (s⁻¹ * s⁻¹) * (star (phase x) * phase x) := by ring
          _ = _ := by rw [square, unit, mul_one]
      · simp [phasedClassChart, inClass]
    simp only [Matrix.conjTranspose_apply, term, Matrix.one_apply_eq]
    rw [← Finset.sum_filter, Finset.sum_const, count, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr positive.ne')]
  · rw [Matrix.one_apply_ne same]
    apply Finset.sum_eq_zero
    intro x _
    by_cases inClass : label x = c
    · have off : label x ≠ d := fun h => same (inClass.symm.trans h)
      simp [phasedClassChart, off]
    · simp [phasedClassChart, inClass]

/-- Multiply the balanced coarse-fine pair into its original fine
coordinate, with the one prescribed phase. -/
def rightCarryFusion {F : Type*} [Zero F] [DecidableEq J] [DecidableEq C]
    (parent : J → C) (phase : J → F) : Matrix J (C × J) F :=
  Matrix.of fun j p => if p = (parent j,j) then phase j else 0

variable [DecidableEq J] [DecidableEq C]

/-- The output chart reads each fine basis vector once. -/
theorem rightCarryFusion_coisometry [Fintype J] [Fintype C]
    (parent : J → C) (phase : J → ℂ) (unit : ∀ j, star (phase j) * phase j = 1) :
    rightCarryFusion parent phase * (rightCarryFusion parent phase)ᴴ = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rightCarryFusion, Matrix.of_apply]
  rw [Finset.sum_eq_single (parent j,j)]
  · by_cases same : j = k
    · subst k
      simp only [ite_true, Matrix.one_apply_eq]
      rw [mul_comm, unit]
    · have off : (parent j,j) ≠ (parent k,k) := fun h => same (congrArg Prod.snd h)
      simp [off, same]
  · intro p _ off
    simp [off]
  · simp

/-- The initial projector selects exactly the balanced coordinates
of the ordered coarse and fine factors. -/
theorem rightCarryFusion_initialProjection [Fintype J]
    (parent : J → C) (phase : J → ℂ) (unit : ∀ j, star (phase j) * phase j = 1) :
    (rightCarryFusion parent phase)ᴴ * rightCarryFusion parent phase =
      Matrix.diagonal (fun p => if p.1 = parent p.2 then 1 else 0) := by
  ext ⟨c,j⟩ ⟨d,k⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rightCarryFusion, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · by_cases cj : c = parent j
    · subst c
      by_cases jk : j = k
      · subst k
        by_cases dj : d = parent j
        · subst d
          simp
          exact unit j
        · simp [dj, Ne.symm dj, Prod.mk.injEq]
      · simp [jk, Ne.symm jk, Prod.mk.injEq]
    · simp [cj, Matrix.diagonal_apply, Prod.mk.injEq]
  · intro a _ off
    simp [Prod.mk.injEq, Ne.symm off]
  · simp

variable [Fintype I] [DecidableEq I] [Fintype J] [Fintype C]

omit [Fintype C] in
/-- The graded COPY on the original physical port reads the
balanced fusion. The only discarded normalization is the positive
square root of the coarse class width. -/
theorem coordinateProduct_phasedClassCharts
    (fine : I → J) (parent : J → C) (small large : ℕ)
    (wPhase uPhase : I → ℂ) (phase : J → ℂ)
    (changePhase : ∀ x, uPhase x = phase (fine x) * wPhase x) :
    let U := phasedClassChart (parent ∘ fine) large uPhase
    let D := phasedClassChart fine small (fun _ => 1)
    let W := phasedClassChart fine small wPhase
    (coordinateCopy (C := I))ᴴ * (U ⊗ₖ D) =
      (balancedCopyScale large)⁻¹ • (W * rightCarryFusion parent phase) := by
  intro U D W
  ext x ⟨c,j⟩
  have mulEntry : (((coordinateCopy (C := I))ᴴ * (U ⊗ₖ D)) x (c,j)) = U x c * D x j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (x,x)]
    · simp [coordinateCopy]
    · intro p _ off
      simp [coordinateCopy, off]
    · simp
  rw [mulEntry, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.sum_eq_single j]
  · by_cases same : fine x = j
    · subst j
      by_cases reaches : parent (fine x) = c
      · subst c
        simp only [U, D, W, phasedClassChart, Matrix.of_apply, Function.comp_apply, ite_true,
          rightCarryFusion, mul_one, changePhase]
        ring
      · simp [U, D, W, phasedClassChart, rightCarryFusion, reaches, Ne.symm reaches]
    · simp [D, W, phasedClassChart, same]
  · intro k _ off
    simp [rightCarryFusion, Prod.mk.injEq, Ne.symm off]
  · simp

/-- Restrict the sequential passage to the balanced coordinates
and read it on the original fine chart. -/
def rightCarryPassage (parent : J → C) (phase : J → ℂ)
    (P : Matrix ((C × J) × I) (I × (C × J)) ℂ) : Matrix (J × I) (I × J) ℂ :=
  restrictProbePassage (rightCarryFusion parent phase)ᴴ P

/-- The matched source basis vector is passed without relabelling
or an extra scalar. -/
theorem rightCarryPassage_at_matched
    (fine : I → J) (parent : J → C) (phase : J → ℂ)
    (unit : ∀ j, star (phase j) * phase j = 1)
    (P : Matrix ((C × J) × I) (I × (C × J)) ℂ)
    (matched : ∀ y, P *ᵥ Pi.single (y,(parent (fine y),fine y)) 1 =
      Pi.single ((parent (fine y),fine y),y) 1) (y : I) :
    rightCarryPassage parent phase P *ᵥ Pi.single (y, fine y) 1 =
      Pi.single (fine y,y) 1 := by
  let F := rightCarryFusion parent phase
  let i := (y,(parent (fine y),fine y))
  let o := ((parent (fine y),fine y),y)
  have input : (((1 : Matrix I I ℂ) ⊗ₖ Fᴴ) *ᵥ Pi.single (y,fine y) 1) =
      (star (phase (fine y))) • Pi.single i 1 := by
    rw [Matrix.mulVec_single]
    funext ⟨u,p⟩
    simp only [Matrix.col_apply, Matrix.kronecker_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      F, rightCarryFusion, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, i, Pi.single_apply, Prod.mk.injEq]
    by_cases same : u = y <;> by_cases pSame : p = (parent (fine y),fine y) <;> simp [same,pSame]
  have output : ((F ⊗ₖ (1 : Matrix I I ℂ)) *ᵥ Pi.single o 1) =
      phase (fine y) • Pi.single (fine y,y) 1 := by
    rw [Matrix.mulVec_single]
    funext ⟨k,u⟩
    simp only [Matrix.col_apply, Matrix.kronecker_apply, Matrix.one_apply, o, F, rightCarryFusion,
      Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
    by_cases same : k = fine y
    · subst k
      by_cases addr : u = y <;> simp [addr]
    · simp [same, Ne.symm same]
  unfold rightCarryPassage
  change restrictProbePassage Fᴴ P *ᵥ _ = _
  rw [restrictProbePassage_eq_compression, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, input, Matrix.mulVec_smul,
    show P *ᵥ Pi.single i 1 = Pi.single o 1 from matched y, Matrix.mulVec_smul,
    output, smul_smul, unit, one_smul]

/-- The matched input for both individual crossings passes the
original ordered coarse and fine slots. -/
theorem successiveRightCarry_at_matched
    (L : Matrix (C × I) (I × C) ℂ) (R : Matrix (J × I) (I × J) ℂ)
    (fine : I → J) (parent : J → C)
    (lMatch : ∀ y, L *ᵥ Pi.single (y,parent (fine y)) 1 = Pi.single (parent (fine y),y) 1)
    (rMatch : ∀ y, R *ᵥ Pi.single (y,fine y) 1 = Pi.single (fine y,y) 1) (y : I) :
    successiveCarrierPassage L R *ᵥ Pi.single (y,(parent (fine y),fine y)) 1 =
      Pi.single ((parent (fine y),fine y),y) 1 := by
  rw [Matrix.mulVec_single]
  funext ⟨⟨c,j⟩,z⟩
  have hl := lMatch y
  have hr := rMatch y
  rw [Matrix.mulVec_single] at hl hr
  have left (k : I) : L (c,k) (y,parent (fine y)) =
      if (c,k) = (parent (fine y),y) then 1 else 0 := by
    simpa only [MulOpposite.op_one, one_smul, Matrix.col_apply, Pi.single_apply] using congrFun hl (c,k)
  have right : R (j,z) (y,fine y) = if (j,z) = (fine y,y) then 1 else 0 := by
    simpa only [MulOpposite.op_one, one_smul, Matrix.col_apply, Pi.single_apply] using congrFun hr (j,z)
  rw [MulOpposite.op_one, one_smul, Matrix.col_apply, successiveCarrierPassage_apply]
  simp only [left]
  rw [Finset.sum_eq_single y]
  · rw [right]
    by_cases a : c = parent (fine y) <;> by_cases b : j = fine y <;> by_cases d : z = y <;>
      simp [a, b, d]
  · intro k _ off
    simp [off]
  · simp

/-- The two base COPY passages have projection blocks on the
ordered coarse-fine word. -/
theorem successiveRightCarry_blocks
    {D E F : Type} [Fintype D] [Fintype E] [Fintype F] [DecidableEq D] [DecidableEq E] [DecidableEq F]
    (L : Matrix (E × D) (D × E) ℂ) (R : Matrix (F × D) (D × F) ℂ)
    (left : CheckerboardBlockProjections L) (right : CheckerboardBlockProjections R) :
    CheckerboardBlockProjections (successiveCarrierPassage L R) := by
  have unit := successiveCarrierPassage_unitary L R left.unitary.1 left.unitary.2 right.unitary.1 right.unitary.2
  refine checkerboardBlockProjections_of_unitary_blocks _ unit.1 unit.2 ?_ ?_
  · intro j i
    rw [passageBlock_successiveCarrierPassage]
    change (∑ k : D, passageBlock L k i ⊗ₖ passageBlock R j k)ᴴ = _
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, (left.hermitian _ _).eq,
      (right.hermitian _ _).eq]
  · intro j i
    change passageBlock _ j i * passageBlock _ j i = passageBlock _ j i
    simp only [passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum, ← Matrix.mul_kronecker_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single k]
    · rw [(left.idempotent k i).eq, (right.idempotent j k).eq]
    · intro m _ off
      rw [left.columnProduct, ite_eq_right off, Matrix.zero_kronecker]
    · simp

end SymPlGH.CopyPartition
