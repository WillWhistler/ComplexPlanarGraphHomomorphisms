module
public import SymPlGH.Paper.Section15PiecesChartSummandDirectCore
public import SymPlGH.Paper.Section15PiecesChartLoopSwap

@[expose] public section
noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice sum_kronecker_place kronecker_sum_place)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace ChartDirect

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T} {CR : MaskedHadamardClassNumbering Hc S}
  {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (Z : Matrix (stringWire d (loopWord true)) I ℂ)
  (A : Matrix (stringWire d (loopWord true)) J ℂ)
  (hZ : Zᴴ * Z = 1) (hZ' : Z * Zᴴ = centreProj d true)
  (hA : Aᴴ * A = 1) (hA' : A * Aᴴ = gradeZeroProj d (loopWord true))

private theorem centre_cross :
    loopCross d true * (centreProj d true ⊗ₖ gradeZeroProj d (loopWord true)) =
      (gradeZeroProj d (loopWord true) ⊗ₖ centreProj d true) * loopCross d true := by
  let L := loopWord true
  let P := GradeZeroString.ofActual d L (gradeZeroProj_actual d _)
  have hp := centreProj_spec d true
  have he : centreProj d true * gradeZeroProj d (loopWord true) = centreProj d true := by
    have he := congrArg Matrix.conjTranspose hp.2.2.1
    rwa [Matrix.conjTranspose_mul, hp.1, (gradeZeroProj_isOrth d _).hermitian] at he
  have h := stringCross_intertwine L L P P
  have h' := stringCross_symm L L P P
  exact symm_ranges _ _ P.P P.P P.P (centreProj d true) h' h' h h h
    (stringCross_wireProj L L P P hp.2.2.2.1 hp.2.1) P.idem P.idem hp.2.2.1 he

include hZ hZ' hA hA' in
theorem cross :
    loopCross d true * (Z ⊗ₖ A) = (A ⊗ₖ Z) * ((Aᴴ ⊗ₖ Zᴴ) * loopCross d true * (Z ⊗ₖ A)) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hA', hZ', ← centre_cross,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, centre_mul_iso hZ hZ', zeroAlg_mul_iso hA hA']

include hZ hZ' hA hA' in
theorem partial_cross :
    ((1 : Matrix (stringWire d (loopWord true)) _ ℂ) ⊗ₖ Zᴴ) * loopCross d true *
      (Z ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) _ ℂ)) * ((1 : Matrix I I ℂ) ⊗ₖ A) =
      (A ⊗ₖ (1 : Matrix I I ℂ)) * ((Aᴴ ⊗ₖ Zᴴ) * loopCross d true * (Z ⊗ₖ A)) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_assoc, cross d Z A hZ hZ' hA hA', ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hZ]

include hZ hZ' hA hA' in
theorem mul_cross :
    loopMul d true * (Z ⊗ₖ A) = loopMul d true * (A ⊗ₖ Z) * ((Aᴴ ⊗ₖ Zᴴ) * loopCross d true * (Z ⊗ₖ A)) := by
  have hL : loopProj d true * Z = Z := by
    have h0 : loopProj d true * centreProj d true = centreProj d true := by
      rw [centreProj, ← Matrix.mul_assoc, loopProj_comm, Matrix.mul_assoc, (loopProj_spec d true).2.2.2.1.idempotent]
    rw [← centre_mul_iso hZ hZ', ← Matrix.mul_assoc, h0]
  have he := congrArg (· * (Z ⊗ₖ A)) (chart_loop_exchange d)
  rw [Matrix.mul_assoc, Matrix.mul_assoc (loopMul d true * loopCross d true),
    ← Matrix.mul_kronecker_mul, hL, zeroAlg_mul_iso hA hA', Matrix.mul_assoc,
    cross d Z A hZ hZ' hA hA', ← Matrix.mul_assoc] at he
  exact he

end ChartDirect

end SymPlGH.Paper.Section15Steps
