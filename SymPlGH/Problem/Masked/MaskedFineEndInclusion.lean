module

public import SymPlGH.Problem.Masked.MaskedFineSourceLines
public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndDiagonal
public import SymPlGH.Core.Native.NativeSameClassProduct
public import SymPlGH.Core.CarrierPassageTensorBlocks

/-!
# Embed the fine code in the endomorphisms of its reference mask

The coordinates of the reference mask followed by its dual
read matrix entries in transposed order. The signed source
reads the associated embedding with the physical class-size factor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH SymPlGH.CopyPartition
open scoped Classical Matrix Kronecker BigOperators

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
  {C : MaskedHadamardClassNumbering H S} (F : MaskedDoubleHadamardForm C)

local notation "D" => Fin (Fintype.card (Fin q) / S.card)
local notation "A" => F.columnFactor C.referenceClass
local notation "B" => F.referenceSourceBasis
local notation "Jf" => Matrix.submatrix (hadamardClassIncidence : Matrix (D × S) S ℂ) C.row (Equiv.refl S)

/-- An endomorphism of the reference mask in the original two-rail coordinates. -/
def referenceSourceEndInclusion : Matrix (S × S) S ℂ :=
  let U : Matrix (S × S) (S × S) ℂ := (B).map star ⊗ₖ B
  U * (coordinateCopy (C := S))

/-- The reference source end inclusion has entry `conj(B(a, c)) · B(b, c)` at `((a, b), c)`. -/
theorem referenceSourceEndInclusion_apply (a b c : S) :
    F.referenceSourceEndInclusion (a,b) c = star (B a c) * B b c := by
  first | rw [referenceSourceEndInclusion, mul_coordinateCopy_apply, Matrix.kronecker_apply, Matrix.map_apply] | (rw [referenceSourceEndInclusion]; dsimp only; rw [mul_coordinateCopy_apply, Matrix.kronecker_apply, Matrix.map_apply])

private theorem referenceSourcePairBasis_isometry :
    let U : Matrix (S × S) (S × S) ℂ := (B).map star ⊗ₖ B
    Uᴴ * U = 1 := by
  have iso := F.referenceSourceBasis_unitary.1
  have mate : ((B).map star)ᴴ * (B).map star = 1 := by
    rw [show ((B).map star)ᴴ = Bᵀ from by ext i j; exact star_star (B j i)]
    simpa only [Matrix.transpose_mul, Matrix.conjTranspose_transpose, Matrix.transpose_one] using
      congrArg Matrix.transpose iso
  dsimp only
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, mate, iso, Matrix.one_kronecker_one]

/-- The reference source end inclusion is an isometry. -/
theorem referenceSourceEndInclusion_isometry :
    F.referenceSourceEndInclusionᴴ * F.referenceSourceEndInclusion = 1 := by
  let U : Matrix (S × S) (S × S) ℂ := (B).map star ⊗ₖ B
  have iso : Uᴴ * U = 1 := F.referenceSourcePairBasis_isometry
  change (U * (coordinateCopy (C := S)))ᴴ * (U * (coordinateCopy (C := S))) = 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, iso, Matrix.one_mul,
    coordinateCopy_isometry]

/-- The end inclusion maps a vector to the entries of the conjugated diagonal. -/
theorem referenceSourceEndInclusion_mulVec (v : S → ℂ) :
    F.referenceSourceEndInclusion *ᵥ v = ChannelProjection.entries (B * Matrix.diagonal v * Bᴴ)ᵀ := by
  funext ⟨a,b⟩
  rw [Matrix.mulVec, dotProduct]
  change (∑ x, F.referenceSourceEndInclusion (a,b) x * v x) = (B * Matrix.diagonal v * Bᴴ) b a
  rw [Matrix.mul_apply]
  simp_rw [F.referenceSourceEndInclusion_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The reference source end inclusion sends the all-ones vector to the entries of the identity
    matrix. -/
theorem referenceSourceEndInclusion_unit :
    F.referenceSourceEndInclusion *ᵥ (fun _ : S => 1) =
      ChannelProjection.entries (1 : Matrix S S ℂ)ᵀ := by
  rw [F.referenceSourceEndInclusion_mulVec, Matrix.diagonal_one, Matrix.mul_one,
    F.referenceSourceBasis_unitary.2]

/-- Changing the orthonormal basis of the host transports both
rails, with conjugate coefficients on the dual rail. -/
private theorem reverseEndPassage_referenceBasis_slide
    (L : Matrix (S × S) (S × S) ℂ) (z y : S) :
    let U : Matrix (S × S) (S × S) ℂ := (B).map star ⊗ₖ B
    let L' := transportCodePassage (B)ᴴ L
    passageBlock (reverseEndPassage L) z y * U = U * passageBlock (reverseEndPassage L') z y := by
  intro U L'
  have coiso := F.referenceSourceBasis_unitary.2
  have dualCoiso : (B).map star * (B)ᵀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.conjTranspose_transpose, Matrix.transpose_one] using
      congrArg Matrix.transpose coiso
  have forward (a b : S) : passageBlock L a b * B = B * passageBlock L' a b := by
    rw [show L' = transportCodePassage (B)ᴴ L from rfl, transportCodePassage_block,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B (B)ᴴ, coiso, Matrix.one_mul]
  have turned (a b : S) : passageBlock (checkerboardMatePassage L) a b * (B).map star =
      (B).map star * passageBlock (checkerboardMatePassage L') a b := by
    rw [checkerboardMatePassage_block, checkerboardMatePassage_block,
      show L' = transportCodePassage (B)ᴴ L from rfl, transportCodePassage_block,
      Matrix.conjTranspose_conjTranspose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.conjTranspose_transpose, ← Matrix.mul_assoc ((B).map star),
      dualCoiso, Matrix.one_mul]
  exact successiveCarrierPassage_hostChart_slide _ _ _ _ _ _ turned forward z y

/-- The invariant fine subspace is the ordinary diagonal in the
reference line basis. Its compression is the diagonal restriction there. -/
theorem referenceSourceEndInclusion_restrict (L : Matrix (S × S) (S × S) ℂ)
    (keeps : ∀ a b (v : S → ℂ), ∃ w : S → ℂ,
      passageBlock (reverseEndPassage L) a b *ᵥ (F.referenceSourceEndInclusion *ᵥ v) =
        F.referenceSourceEndInclusion *ᵥ w) :
    let L' := transportCodePassage (B)ᴴ L
    (∀ a b (v : S → ℂ), ∃ w : S → ℂ,
      passageBlock (reverseEndPassage L') a b *ᵥ (coordinateCopy *ᵥ v) = coordinateCopy *ᵥ w) ∧
      restrictProbePassage F.referenceSourceEndInclusion (reverseEndPassage L) = reverseEndCoarsePassage L' := by
  intro L'
  let U : Matrix (S × S) (S × S) ℂ := (B).map star ⊗ₖ B
  let Δ := coordinateCopy (C := S)
  have iso : Uᴴ * U = 1 := F.referenceSourcePairBasis_isometry
  have slide (a b : S) := F.reverseEndPassage_referenceBasis_slide L a b
  have blocks (a b : S) : Uᴴ * passageBlock (reverseEndPassage L) a b * U =
      passageBlock (reverseEndPassage L') a b := by
    rw [Matrix.mul_assoc, show _ * U = _ from slide a b,
      ← Matrix.mul_assoc Uᴴ U, iso, Matrix.one_mul]
  constructor
  · intro a b v
    obtain ⟨w, h⟩ := keeps a b v
    refine ⟨w,?_⟩
    have h' := congrArg (fun x => Uᴴ *ᵥ x) h
    change Uᴴ *ᵥ (passageBlock (reverseEndPassage L) a b *ᵥ ((U * Δ) *ᵥ v)) =
      Uᴴ *ᵥ ((U * Δ) *ᵥ w) at h'
    simp only [Matrix.mulVec_mulVec] at h'
    let T := passageBlock (reverseEndPassage L) a b
    change (Uᴴ * (T * (U * Δ))) *ᵥ v = (Uᴴ * (U * Δ)) *ᵥ w at h'
    rw [← Matrix.mul_assoc T U Δ, ← Matrix.mul_assoc Uᴴ (T * U) Δ,
      ← Matrix.mul_assoc Uᴴ T U, show Uᴴ * T * U = _ from blocks a b,
      ← Matrix.mul_assoc Uᴴ U, iso, Matrix.one_mul] at h'
    simpa only [Matrix.mulVec_mulVec] using h'
  · ext ⟨x,a⟩ ⟨b,y⟩
    change (passageBlock (restrictProbePassage F.referenceSourceEndInclusion (reverseEndPassage L)) a b) x y =
      (passageBlock (restrictProbePassage Δ (reverseEndPassage L')) a b) x y
    rw [restrictProbePassage_block, restrictProbePassage_block]
    change ((U * Δ)ᴴ * passageBlock (reverseEndPassage L) a b * (U * Δ)) x y = _
    let T := passageBlock (reverseEndPassage L) a b
    change ((U * Δ)ᴴ * T * (U * Δ)) x y = _
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T U Δ, ← Matrix.mul_assoc Uᴴ (T * U) Δ,
      ← Matrix.mul_assoc Uᴴ T U, show Uᴴ * T * U = _ from blocks a b]

/-- For a Hadamard matrix, column `c` of the reference source end inclusion is the entry vector of
    the transposed fine source corner at `c`. -/
theorem referenceSourceEndInclusion_col (hadamard : Matrix.IsHadamard H) (c : S) :
    F.referenceSourceEndInclusion.col c = ChannelProjection.entries (C.fineSourceCorner c)ᵀ := by
  funext ⟨a,b⟩
  rw [F.fineSourceCorner_eq_line hadamard c]
  simp only [Matrix.col_apply, F.referenceSourceEndInclusion_apply, ChannelProjection.entries, Matrix.transpose_apply,
    Matrix.mul_apply, Fintype.sum_unique, Matrix.submatrix_apply, id_eq, Matrix.conjTranspose_apply]
  exact mul_comm _ _

/-- The square of the class factor is rational, so the two-sided
restriction can be paid in the original coefficient field. -/
def referenceSourceEndScale (_C : MaskedHadamardClassNumbering H S) : ℂ :=
  (q : ℂ) * hadamardClassScale D

/-- The reference source end scale is self-conjugate. -/
theorem referenceSourceEndScale_star (C : MaskedHadamardClassNumbering H S) :
    star (referenceSourceEndScale C) = referenceSourceEndScale C := by
  simp [referenceSourceEndScale, hadamardClassScale_adjoint]

/-- The square of the reference source end scale is `q^2` divided by the number of classes. -/
theorem referenceSourceEndScale_sq (C : MaskedHadamardClassNumbering H S) :
    referenceSourceEndScale C * referenceSourceEndScale C = (q : ℂ)^2 / Fintype.card D := by
  unfold referenceSourceEndScale
  calc
    _ = (q : ℂ)^2 * (hadamardClassScale D * hadamardClassScale D) := by ring
    _ = _ := by rw [hadamardClassScale_mul_self, div_eq_mul_inv]

/-- The coefficient of the original signed star before its two masks. -/
def sourceStarMatrix (H : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q × Fin q) (Fin q) ℂ :=
  Matrix.of fun p x => H x p.1 * star (H x p.2)

private theorem sourceStarMatrix_maskCoeff (hadamard : Matrix.IsHadamard H) (a b : S) (x : Fin q) :
    sourceStarMatrix H (C.column.symm (C.referenceClass,a),C.column.symm (C.referenceClass,b)) x =
      A (C.row x).2 a * star (A (C.row x).2 b) := by
  have coeff (s : S) : H x (C.column.symm (C.referenceClass,s)) = H x C.anchor.val * A (C.row x).2 s := by
    rw [F.exactValue, C.column.apply_symm_apply, F.anchor, one_mul]
  change H x (C.column.symm (C.referenceClass,a)) * star (H x (C.column.symm (C.referenceClass,b))) = _
  rw [coeff, coeff, star_mul]
  calc
    _ = (star (H x C.anchor.val) * H x C.anchor.val) * (A (C.row x).2 a * star (A (C.row x).2 b)) := by ring
    _ = _ := by rw [Unitary.star_mul_self_of_mem (hadamard.apply_mem _ _), one_mul]

/-- Both signed output masks and the neutral input fine projector
restrict the same physical source to the fine endomorphism embedding. -/
theorem sourceStarMatrix_compress (hadamard : Matrix.IsHadamard H) :
    let E := C.referenceMaskInclusion
    (E ⊗ₖ E)ᴴ * (sourceStarMatrix H * Jf) = referenceSourceEndScale C • F.referenceSourceEndInclusion := by
  intro E
  let i (s : S) := C.column.symm (C.referenceClass,s)
  let _ : Nonempty S := ⟨C.anchor⟩
  let α := hadamardClassScale S
  let β := hadamardClassScale D
  have size : (q : ℂ) = (Fintype.card D : ℂ) * (Fintype.card S : ℂ) := by
    have h := (Fintype.card_congr C.row).trans (Fintype.card_prod D S)
    simp only [Fintype.card_fin] at h ⊢
    exact_mod_cast h
  have scale : (q : ℂ) * β * (α * α) = (Fintype.card D : ℂ) * β := by
    rw [show α * α = (Fintype.card S : ℂ)⁻¹ from hadamardClassScale_mul_self, size]
    rw [mul_right_comm (Fintype.card D : ℂ), mul_assoc, mul_right_comm _ β,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]
  ext ⟨a,b⟩ c
  have select : ((E ⊗ₖ E)ᴴ * (sourceStarMatrix H * Jf)) (a,b) c =
      (sourceStarMatrix H * Jf) (i a,i b) c := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [E, i, Matrix.conjTranspose_apply,
      MaskedHadamardClassNumbering.referenceMaskInclusion_apply, apply_ite, ite_mul]
  rw [select, Matrix.mul_apply]
  have contribution (x : Fin q) :
      sourceStarMatrix H (i a,i b) x * (Jf) x c =
        if (C.row x).2 = c then A c a * star (A c b) * β else 0 := by
    rw [F.sourceStarMatrix_maskCoeff hadamard]
    by_cases h : (C.row x).2 = c
    · simp [hadamardClassIncidence, h, β]
    · simp [hadamardClassIncidence, h]
  simp_rw [contribution]
  calc
    _ = ∑ x : D × S, if x.2 = c then A c a * star (A c b) * β else 0 :=
      Fintype.sum_equiv C.row _ _ (fun _ => rfl)
    _ = (Fintype.card D : ℂ) * (A c a * star (A c b) * β) := by
      simp [Fintype.sum_prod_type, nsmul_eq_mul]
    _ = _ := by
      simp only [Matrix.smul_apply, smul_eq_mul, F.referenceSourceEndInclusion_apply,
        referenceSourceBasis, Matrix.conjTranspose_apply, star_mul, hadamardClassScale_adjoint, star_star,
        referenceSourceEndScale]
      calc
        _ = ((Fintype.card D : ℂ) * β) * (A c a * star (A c b)) := by ring
        _ = ((q : ℂ) * β * (α * α)) * (A c a * star (A c b)) := by rw [scale]
        _ = _ := by ring

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm
