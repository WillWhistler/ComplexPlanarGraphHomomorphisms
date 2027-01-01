module

public import SymPlGH.Paper.Section15PiecesChartGramCore
public import SymPlGH.Paper.Section15NumberingPartialTrace

/-!
# The right frame action before closing the doubled wire
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Classical
open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

open SymPlGH.Evaluation.Odd.Codes
open scoped ComplexOrder

open SymPlGH.Evaluation.Odd.Codes
variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords)
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (V : F.Carrier X) (W : F.Carrier Y)

/-- The action followed by the list projection and the adjoint action,
in frame coordinates before reassociating the last two legs. -/
theorem chart_frameRight_before_trace (B : Matrix Y (X × Y) ℂ)
    (hB : FrobCodeFamily.Carrier.Hom (V.tensor W) W B)
    (M : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ)
    (hM : ∀ z, frameRight C W z * M = M * frameRight C W z) (z : C.frameCode.H → ℂ) :
    let e := (Equiv.prodAssoc C.frameCode.H X Y).symm
    let L := chartActBeside C.frameCode.H B
    let T := (Lᴴ * M * L).submatrix e e
    frameRight C (V.tensor W) z * T = T * frameRight C (V.tensor W) z := by
  let L := (1 : Matrix C.frameCode.H C.frameCode.H ℂ) ⊗ₖ B
  have h (a : C.frameCode.H → ℂ) : frameRight C W a * L = L * frameRight C (V.tensor W) a :=
    frameRight_hom C hB a
  have hh := congrArg Matrix.conjTranspose (h (frameRightStar C z))
  rw [Matrix.conjTranspose_mul _ L, Matrix.conjTranspose_mul L, frameRight_conjTranspose,
    frameRight_conjTranspose] at hh
  let e := (Equiv.prodAssoc C.frameCode.H X Y).symm
  have hl : ((chartActBeside C.frameCode.H B)ᴴ * M * chartActBeside C.frameCode.H B).submatrix e e =
      Lᴴ * M * L := by
    let i := Equiv.refl (C.frameCode.H × Y)
    have hl' : (chartActBeside C.frameCode.H B).submatrix i e = L := by
      ext ⟨a,y⟩ ⟨b,x,w⟩
      rfl
    rw [← Matrix.submatrix_mul_equiv _ _ e i e, ← Matrix.submatrix_mul_equiv _ _ e i i,
      ← Matrix.conjTranspose_submatrix, hl']
    rfl
  dsimp only
  rw [hl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hh]
  rw [Matrix.mul_assoc Lᴴ (frameRight C W z) M, hM z, ← Matrix.mul_assoc Lᴴ M (frameRight C W z),
    Matrix.mul_assoc (Lᴴ * M) (frameRight C W z) L, h z, Matrix.mul_assoc (Lᴴ * M) L]
end SymPlGH.Paper.Section15Steps

