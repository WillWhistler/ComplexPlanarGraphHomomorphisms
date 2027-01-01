module

public import SymPlGH.Problem.Cyclic.CyclicFramedPresentation
public import SymPlGH.Problem.BlackFace.BlackFaceFineCyclicHadamard

/-!
# The checkerboard compiler in the framed local presentation

The fixed unitary normalization and the entry period determine the
Hadamard block and its common tag period. Legal even-degree inputs
use the original mark rows and recover values in the local field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedCyclicPresentation

open SymPlGH.Record SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
    {D : FramedProductData P R} {entry : ℕ} (C : FramedCyclicPresentation D entry)

local notation "Local" => localPalette D entry
private abbrev V := valueBitEncoding P.field.toValueCodecPresentation

/-- The entries of the original local block have the full tag period. -/
theorem tagPeriod_block_pow (i j : Fin q) : D.presentation.block i j ^ C.tagPeriod = 1 := by
  obtain ⟨k,h⟩ := C.entryDivides
  rw [h,pow_mul,C.entryPeriodic,one_pow]

include C in
/-- Removing the fixed unitary normalization gives the unscaled
Hadamard chart in its original field embedding. -/
theorem local_isHadamard (positive : 0 < q) :
    Matrix.IsHadamard (fun i j => D.presentation.field.complexEmbedding (D.presentation.block i j)) := by
  let M : Matrix (Fin q) (Fin q) ℂ := fun i j => D.presentation.field.complexEmbedding (D.presentation.block i j)
  let U : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    C.field.complexEmbedding (((D.presentation.coefficientExtend C.embed.toRingHom).edgeScaled C.root⁻¹).block i j)
  let ρ : ℂ := (Real.sqrt (q : ℝ) : ℂ)
  have normRead : U = ρ⁻¹ • M := by
    ext i j
    change U i j = ρ⁻¹ * M i j
    exact (cyclicNormalizedBlock_apply C.embed C.root C.preserve C.readRoot i j).trans (by
      change M i j / ρ = ρ⁻¹ * M i j
      rw [div_eq_mul_inv,mul_comm])
  have live : ρ ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr positive)).ne'
  have starRoot : star ρ = ρ := by simp [ρ]
  have square : ρ * ρ = (q : ℂ) := by
    rw [← pow_two]
    dsimp only [ρ]
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg q),Complex.ofReal_natCast]
  have denormalized : M = ρ • U := by
    rw [normRead,smul_smul,mul_inv_cancel₀ live,one_smul]
  have gram : U * U.conjTranspose = 1 :=
    (Unitary.mem_iff.mp (show U ∈ _root_.unitary (Matrix (Fin q) (Fin q) ℂ) from C.unitary)).2
  have count : (Fintype.card (Fin q) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr positive.ne'
  change M.IsHadamard
  apply Matrix.IsHadamard.of_mul_conjTranspose (A := M) ?_ ?_ (IsRegular.of_ne_zero count)
  · intro i j
    have powers : M i j ^ entry = 1 := by
      change D.presentation.field.complexEmbedding (D.presentation.block i j) ^ entry = 1
      rw [← map_pow,C.entryPeriodic,map_one]
    have unit : M i j * star (M i j) = 1 :=
      unitPhase_mul_star (M i j) (Complex.norm_eq_one_of_pow_eq_one powers C.entryPositive.ne')
    exact Unitary.mem_iff.mpr ⟨(mul_comm _ _).trans unit,unit⟩
  · rw [denormalized,Matrix.conjTranspose_smul,starRoot,Matrix.smul_mul,Matrix.mul_smul,
      gram,smul_smul,square,Fintype.card_fin]

variable (positive : 0 < q)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (compatible : ∀ z, D.presentation.field.complexEmbedding (conj z) = star (D.presentation.field.complexEmbedding z))
    (leftChart : FieldReaderClassChart conj (leftSquareRows D.presentation) q)
    (rightChart : FieldReaderClassChart conj (rightSquareRows D.presentation) q)

end SymPlGH.TwoSorted.FramedCyclicPresentation
