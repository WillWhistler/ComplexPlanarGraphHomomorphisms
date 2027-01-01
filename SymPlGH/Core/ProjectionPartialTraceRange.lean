module

public import SymPlGH.Core.PartialTraceIsometricSupport
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Projection ranges from a partial trace

An orthogonal projection whose normalized marginal is a projection
acts as that marginal tensored with the traced identity. The trace
against the complementary range vanishes, and the common trace
then determines the supported projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open Matrix
open scoped Classical Matrix Kronecker ComplexOrder

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Tracing out the second factor preserves the trace. -/
theorem trace_traceSecondFactor (Z : Matrix (I × J) (I × J) ℂ) :
    (traceSecondFactor Z).trace = Z.trace := by
  simp only [trace, diag, traceSecondFactor, Matrix.of_apply, Fintype.sum_prod_type]

omit [Fintype I] in
/-- Tracing out the second factor preserves positive semidefiniteness. -/
theorem traceSecondFactor_posSemidef {Z : Matrix (I × J) (I × J) ℂ}
    (h : Z.PosSemidef) : (traceSecondFactor Z).PosSemidef := by
  have sum : traceSecondFactor Z = ∑ j : J, Z.submatrix (fun i => (i,j)) (fun i => (i,j)) := by
    ext x y
    simp only [traceSecondFactor, Matrix.of_apply, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [sum]
  exact Matrix.posSemidef_sum _ fun j _ => h.submatrix (fun i => (i,j))

private theorem trace_product_traceSecondFactor [DecidableEq J] (A : Matrix I I ℂ) (Z : Matrix (I × J) (I × J) ℂ) :
    (((A ⊗ₖ (1 : Matrix J J ℂ)) * Z)).trace = (A * traceSecondFactor Z).trace := by
  simp only [trace,diag,Fintype.sum_prod_type,Matrix.mul_apply,Matrix.kronecker_apply,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    traceSecondFactor,Matrix.of_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A projection whose partial trace is a given projection is that projection tensored with the
    identity. -/
theorem projection_eq_tensor_of_traceSecondFactor [DecidableEq J]
    (Z : Matrix (I × J) (I × J) ℂ) (P : Matrix I I ℂ)
    (zAdj : Z.IsHermitian) (zProj : IsIdempotentElem Z)
    (pAdj : P.IsHermitian) (pProj : IsIdempotentElem P)
    (marginal : traceSecondFactor Z = (Fintype.card J : ℂ) • P) :
    Z = P ⊗ₖ (1 : Matrix J J ℂ) := by
  let E : Matrix (I × J) (I × J) ℂ := P ⊗ₖ (1 : Matrix J J ℂ)
  have eAdj : Eᴴ = E := by simp only [E,conjTranspose_kronecker,conjTranspose_one,show Pᴴ = P from pAdj]
  have eProj : E * E = E := by
    dsimp only [E]
    rw [← Matrix.mul_kronecker_mul,pProj.eq,one_mul]
  let S : Matrix (I × J) (I × J) ℂ := (1 : Matrix (I × J) (I × J) ℂ) - E
  have sForm : S = (1-P) ⊗ₖ (1 : Matrix J J ℂ) := by
    dsimp only [S,E]
    rw [← Matrix.one_kronecker_one]
    ext ⟨i,x⟩ ⟨j,y⟩
    simp only [Matrix.sub_apply,Matrix.kronecker_apply,sub_mul]
  have sAdj : Sᴴ = S := by
    dsimp only [S]
    rw [conjTranspose_sub,conjTranspose_one,eAdj]
  have sProj : S * S = S := by
    dsimp only [S]
    rw [sub_mul,one_mul,mul_sub,mul_one,eProj,sub_self,sub_zero]
  have traceSZ : (S * Z).trace = 0 := by
    rw [sForm,trace_product_traceSecondFactor,marginal,Matrix.mul_smul,Matrix.sub_mul,one_mul,pProj.eq,
      sub_self,smul_zero,Matrix.trace_zero]
  have gramTrace : ((Z*S)ᴴ * (Z*S)).trace = 0 := by
    rw [conjTranspose_mul,sAdj,show Zᴴ = Z from zAdj,Matrix.mul_assoc S Z,
      ← Matrix.mul_assoc Z Z S,zProj.eq,Matrix.trace_mul_cycle' S Z S,← Matrix.mul_assoc S S Z,sProj]
    exact traceSZ
  have zS := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp gramTrace
  have zE : Z * E = Z := by
    change Z * (1 - E) = 0 at zS
    rw [mul_sub,mul_one] at zS
    exact (sub_eq_zero.mp zS).symm
  have eZ : E * Z = Z := by
    have adj := congrArg Matrix.conjTranspose zE
    simpa only [conjTranspose_mul,eAdj,show Zᴴ = Z from zAdj] using adj
  have traceE : E.trace = Z.trace := by
    dsimp only [E]
    rw [Matrix.trace_kronecker,Matrix.trace_one,← trace_traceSecondFactor Z,marginal,Matrix.trace_smul,
      smul_eq_mul,mul_comm]
  have gram : (E-Z)ᴴ * (E-Z) = E-Z := by
    rw [conjTranspose_sub,eAdj,show Zᴴ = Z from zAdj,sub_mul,mul_sub,mul_sub,eProj,zE,eZ,zProj.eq,sub_self,sub_zero]
  have pos : (E-Z).PosSemidef := gram ▸ Matrix.posSemidef_conjTranspose_mul_self _
  have trace : (E-Z).trace = 0 := by rw [Matrix.trace_sub,traceE,sub_self]
  exact (sub_eq_zero.mp (pos.trace_eq_zero_iff.mp trace)).symm

end SymPlGH
