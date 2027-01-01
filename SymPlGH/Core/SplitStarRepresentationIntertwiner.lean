module

public import SymPlGH.Core.SplitBlockUnitaryCoordinates
public import SymPlGH.Core.AdjointCompatibleSplitRepresentation
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Spatial comparison of trace-equivalent split representations

The trace of each block identity determines its multiplicity.
Equal traces therefore let the two unitary charts be compared
on a single coordinate space.
-/

@[expose] public section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical Kronecker

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {k : ℕ} (d : Fin k → ℕ)

omit [Fintype J] [DecidableEq J] in
private theorem trace_representedBlockId
    (rho : SplitMatrixProduct d →ₐ[ℂ] Matrix I I ℂ) (m : Fin k → ℕ)
    (W : Matrix I (SplitBlockCarrier d m) ℂ) (iso : Wᴴ*W = 1)
    (read : ∀ X : SplitMatrixProduct d, rho X =
      W * Matrix.blockDiagonal' (fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ)) * Wᴴ)
    (a : Fin k) :
    (rho (splitMatrixBlockId d a)).trace = ((d a * m a : ℕ) : ℂ) := by
  rw [read,Matrix.trace_mul_comm _ Wᴴ,← Matrix.mul_assoc Wᴴ W,iso,Matrix.one_mul,
    Matrix.trace_blockDiagonal',Finset.sum_eq_single a]
  · rw [splitMatrixBlockId,Pi.single_eq_same,Matrix.trace_kronecker,Matrix.trace_one,Matrix.trace_one,
      Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
  · intro b _ off
    rw [splitMatrixBlockId,Pi.single_eq_of_ne off,Matrix.zero_kronecker,Matrix.trace_zero]
  · simp

/-- Two faithful split star representations with the same
block traces are related by a unitary verification chart. -/
theorem exists_unitary_of_splitBlockTraces
    (rho : SplitMatrixProduct d →ₐ[ℂ] Matrix I I ℂ)
    (sigma : SplitMatrixProduct d →ₐ[ℂ] Matrix J J ℂ)
    (rhoFaithful : Function.Injective rho) (sigmaFaithful : Function.Injective sigma)
    (rhoStar : ∀ X : SplitMatrixProduct d, rho (fun a => (X a)ᴴ) = (rho X)ᴴ)
    (sigmaStar : ∀ X : SplitMatrixProduct d, sigma (fun a => (X a)ᴴ) = (sigma X)ᴴ)
    (d_pos : ∀ a, 0 < d a)
    (traceEq : ∀ a, (rho (splitMatrixBlockId d a)).trace = (sigma (splitMatrixBlockId d a)).trace) :
    ∃ W : Matrix J I ℂ, Wᴴ*W = 1 ∧ W*Wᴴ = 1 ∧ ∀ X, sigma X = W * rho X * Wᴴ := by
  obtain ⟨m,U,_,uIso,uCoiso,u⟩ := exists_splitBlockUnitaryCoordinates d rho rhoStar d_pos rhoFaithful
  obtain ⟨n,V,_,vIso,vCoiso,v⟩ := exists_splitBlockUnitaryCoordinates d sigma sigmaStar d_pos sigmaFaithful
  have same : m = n := by
    funext a
    have h := traceEq a
    rw [trace_representedBlockId d rho m U uIso u a,trace_representedBlockId d sigma n V vIso v a] at h
    have e : d a * m a = d a * n a := by exact_mod_cast h
    exact Nat.eq_of_mul_eq_mul_left (d_pos a) e
  subst n
  let W := V*Uᴴ
  have wd : Wᴴ = U*Vᴴ := by simp only [W,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  refine ⟨W,?_,?_,fun X => ?_⟩
  · rw [wd,show W = V*Uᴴ from rfl, Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,
      vIso,Matrix.one_mul,uCoiso]
  · rw [wd,show W = V*Uᴴ from rfl, Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,
      uIso,Matrix.one_mul,vCoiso]
  · rw [u X,v X,wd,show W = V*Uᴴ from rfl]
    let A := Matrix.blockDiagonal' (fun a => X a ⊗ₖ (1 : Matrix (Fin (m a)) (Fin (m a)) ℂ))
    change V*A*Vᴴ = (V*Uᴴ) * (U*A*Uᴴ) * (U*Vᴴ)
    symm
    calc
      _ = V * ((Uᴴ*U) * A * (Uᴴ*U)) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [uIso,Matrix.one_mul,Matrix.mul_one]

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A common adjoint operation and the same represented traces
give a unitary intertwiner for two faithful matrix models. -/
theorem exists_unitary_of_starRepresentation_sameTrace
    (rho : A →ₐ[ℂ] Matrix I I ℂ) (sigma : A →ₐ[ℂ] Matrix J J ℂ)
    (faithful : Function.Injective rho) (faithful' : Function.Injective sigma)
    (adjoints : ∀ x : A, ∃ y : A, rho y = (rho x)ᴴ ∧ sigma y = (sigma x)ᴴ)
    (trace : ∀ x : A, (rho x).trace = (sigma x).trace) :
    ∃ W : Matrix J I ℂ, Wᴴ*W = 1 ∧ W*Wᴴ = 1 ∧ ∀ X, sigma X = W * rho X * Wᴴ := by
  obtain ⟨k,d,nonzero,chart,adj⟩ := adjointClosedMatrixRepresentation_compatibleSplit rho faithful
    (fun x => (adjoints x).imp (fun _ h => by exact h.1))
  let p := rho.comp chart.symm.toAlgHom
  let q := sigma.comp chart.symm.toAlgHom
  have words (X : SplitMatrixProduct d) :
      p (fun a => (X a)ᴴ) = (p X)ᴴ ∧ q (fun a => (X a)ᴴ) = (q X)ᴴ := by
    obtain ⟨y,hy,hz⟩ := adjoints (chart.symm X)
    have precise : chart y = fun a => (X a)ᴴ := by
      funext i
      rw [adj (chart.symm X) y hy i,chart.apply_symm_apply]
    rw [← precise]
    change rho (chart.symm (chart y)) = _ ∧ sigma (chart.symm (chart y)) = _
    rw [chart.symm_apply_apply]
    exact ⟨hy,hz⟩
  obtain ⟨W,iso,coiso,compat⟩ := exists_unitary_of_splitBlockTraces d p q
    (faithful.comp chart.symm.injective) (faithful'.comp chart.symm.injective)
    (fun X => (words X).1) (fun X => (words X).2)
    (fun a => Nat.pos_of_ne_zero (nonzero a).out) (fun a => trace (chart.symm (splitMatrixBlockId d a)))
  refine ⟨W,iso,coiso,fun x => ?_⟩
  have h := compat (chart x)
  change sigma (chart.symm (chart x)) = W * rho (chart.symm (chart x)) * Wᴴ at h
  rwa [chart.symm_apply_apply] at h

end SymPlGH.CopyPartition
