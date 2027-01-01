module

public import SymPlGH.Evaluation.Odd.Codes.FrobSlotExchange

/-!
# The action of the slot permutations on the regular frame

Lemma 13.27 (the slot permutations act on the frame by unitary unital algebra automorphisms `α_g`).

In the coordinates of a resolution of the regular frame, a slot permutation acts by the matrix of its slot exchange
(`FrameResolution.α`). It is a unitary action of the slot permutations (`α_one`, `α_mul`, `α_unitary`) by unital
algebra automorphisms (`α_mul_hom`, `α_unit`): the slot exchanges commute with the regular projection, the slotwise
product and the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)

namespace Coords

/-- **The matrix of a slot exchange on the regular frame.** -/
def exchMat (g : C.SlotPerm) : Matrix C.frameCode.H C.frameCode.H ℂ := mat (slotExch C g)

/-- The matrix of a slot exchange commutes with the regular projection. -/
theorem P_mul_exchMat (g : C.SlotPerm) : C.frameCode.P * C.exchMat g = C.exchMat g * C.frameCode.P :=
  congrArg mat (C.slotExch_injProj g)

/-- The matrix of a slot exchange moves the product of the regular frame by both its factors. -/
theorem exchMat_mul_m (g : C.SlotPerm) :
    C.exchMat g * C.frameCode.m = C.frameCode.m * (C.exchMat g ⊗ₖ C.exchMat g) := by
  show mat (slotExch C g) * wordPairMul (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord)) =
    wordPairMul (mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord)) * (mat (slotExch C g) ⊗ₖ mat (slotExch C g))
  rw [wordPairMul_mul_kronecker]
  show (mat (slotExch C g) * mat (F.wordMul C.frameWord ≫ F.injProj C.frameWord)).submatrix id _ = _
  congr 1
  rw [← mat_comp, Category.assoc, ← C.slotExch_injProj, ← Category.assoc, C.wordMul_slotExch, Category.assoc]
  rfl

/-- The matrix of a slot exchange keeps the unit of the regular frame. -/
theorem exchMat_mul_η (g : C.SlotPerm) : C.exchMat g * C.frameCode.η = C.frameCode.η := by
  show mat (slotExch C g) * mat (F.wordUnit C.frameWord ≫ F.injProj C.frameWord) =
    mat (F.wordUnit C.frameWord ≫ F.injProj C.frameWord)
  rw [← mat_comp, Category.assoc, ← C.slotExch_injProj, ← Category.assoc, C.wordUnit_slotExch]

/-- The conjugate transpose of the matrix of a slot exchange is the matrix of the exchange of the inverse. -/
theorem conjTranspose_exchMat (g : C.SlotPerm) : (C.exchMat g)ᴴ = C.exchMat g⁻¹ :=
  congrArg mat (C.adjoint_slotExch g)

/-- The exchange of the identity fixes the frame projection. -/
theorem exchMat_one_mul_P : C.exchMat 1 * C.frameCode.P = C.frameCode.P := by
  show mat (slotExch C 1) * mat (F.injProj C.frameWord) = mat (F.injProj C.frameWord)
  rw [← mat_comp, slotExch_one, Category.comp_id]

/-- The exchange matrices are multiplicative. -/
theorem exchMat_mul (g h : C.SlotPerm) : C.exchMat (g * h) = C.exchMat g * C.exchMat h :=
  congrArg mat (C.slotExch_mul g h)

namespace FrameResolution

variable {C} {k : ℕ} (R : C.FrameResolution k)

/-- The frame projection fixes the resolution isometry. -/
theorem P_mul_ι : C.frameCode.P * R.ι = R.ι := by
  rw [← R.range, Matrix.mul_assoc, R.iso, Matrix.mul_one]

/-- The adjoint resolution isometry absorbs the frame projection. -/
theorem conjTranspose_ι_mul_P : R.ιᴴ * C.frameCode.P = R.ιᴴ := by
  rw [← R.range, ← Matrix.mul_assoc, R.iso, Matrix.one_mul]

/-- **The action of a slot permutation on the frame in the coordinates of the resolution** (Lemma 13.27). -/
def α (g : C.SlotPerm) : Matrix (Fin k) (Fin k) ℂ := R.ιᴴ * C.exchMat g * R.ι

/-- The resolution isometry intertwines the slot action with the exchange matrix. -/
theorem ι_mul_α (g : C.SlotPerm) : R.ι * R.α g = C.exchMat g * R.ι := by
  rw [α, ← Matrix.mul_assoc, ← Matrix.mul_assoc, R.range, P_mul_exchMat, Matrix.mul_assoc, P_mul_ι]

/-- The identity slot permutation acts trivially. -/
theorem α_one : R.α 1 = 1 := by
  have h1 : C.exchMat 1 * R.ι = R.ι := by
    rw [← R.P_mul_ι, ← Matrix.mul_assoc, exchMat_one_mul_P]
  rw [α, Matrix.mul_assoc, h1, R.iso]

/-- The slot action is multiplicative. -/
theorem α_mul (g h : C.SlotPerm) : R.α (g * h) = R.α g * R.α h :=
  calc R.α (g * h) = R.ιᴴ * C.exchMat g * (C.exchMat h * R.ι) := by
        rw [α, exchMat_mul]
        simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * C.exchMat g * (R.ι * R.α h) := by rw [ι_mul_α]
    _ = R.α g * R.α h := by simp only [α, Matrix.mul_assoc]

/-- The adjoint of the action of `g` is the action of `g⁻¹`. -/
theorem conjTranspose_α (g : C.SlotPerm) : (R.α g)ᴴ = R.α g⁻¹ := by
  rw [α, α, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_exchMat, Matrix.mul_assoc]

/-- The slot action is unitary. -/
theorem α_unitary (g : C.SlotPerm) : R.α g * (R.α g)ᴴ = 1 := by
  rw [conjTranspose_α, ← α_mul, mul_inv_cancel, α_one]

/-- **The slot permutations act by algebra automorphisms**: the action of a product is the product of the
actions. -/
theorem α_mul_compMul (g : C.SlotPerm) : R.α g * C.compMul R.ι = C.compMul R.ι * (R.α g ⊗ₖ R.α g) := by
  have hl : R.α g * C.compMul R.ι = R.ιᴴ * (C.exchMat g * C.frameCode.m) * (R.ι ⊗ₖ R.ι) := by
    rw [compMul, α]
    calc R.ιᴴ * C.exchMat g * R.ι * (R.ιᴴ * C.frameCode.m * (R.ι ⊗ₖ R.ι))
        = R.ιᴴ * C.exchMat g * (R.ι * R.ιᴴ * C.frameCode.m) * (R.ι ⊗ₖ R.ι) := by
          simp only [Matrix.mul_assoc]
      _ = R.ιᴴ * (C.exchMat g * C.frameCode.m) * (R.ι ⊗ₖ R.ι) := by
          rw [R.range, C.frameCode.supp.output]
          simp only [Matrix.mul_assoc]
  have hr : C.compMul R.ι * (R.α g ⊗ₖ R.α g) =
      R.ιᴴ * (C.frameCode.m * (C.exchMat g ⊗ₖ C.exchMat g)) * (R.ι ⊗ₖ R.ι) := by
    rw [compMul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ι_mul_α, Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
  rw [hl, hr, exchMat_mul_m]

/-- **The slot permutations keep the unit.** -/
theorem α_mul_compUnit (g : C.SlotPerm) : R.α g * C.compUnit R.ι = C.compUnit R.ι := by
  rw [α, compUnit]
  calc R.ιᴴ * C.exchMat g * R.ι * (R.ιᴴ * C.frameCode.η)
      = R.ιᴴ * (C.exchMat g * (R.ι * R.ιᴴ * C.frameCode.η)) := by simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * C.frameCode.η := by rw [R.range, C.frameCode.supp.unitSupport, exchMat_mul_η]

end FrameResolution

end Coords

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
