module

public import SymPlGH.Paper.Section15PiecesChartSignedReading

/-!
# Columns from the signed unit have even parity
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

open SymPlGH.Algebra.SuperStar SymPlGH.Algebra.Super


/-- A splitting of the unit into two copies of itself forces its parity to be even. -/
theorem chart_signed_nil_even {I : Type} [Fintype I] [DecidableEq I]
    (p : I → ZMod 2) (σ : I ≃ I × I)
    (hs : ∀ i, p i = p (σ i).1 + p (σ i).2) : parityOpS p = 1 := by
  have h := Fintype.card_congr σ
  rw [Fintype.card_prod] at h
  have ht : Fintype.card I ≤ 1 := by nlinarith
  have := Fintype.card_le_one_iff_subsingleton.mp ht
  have hp (i : I) : p i = 0 := by
    have hi := hs i
    rw [Subsingleton.elim (σ i).1 i, Subsingleton.elim (σ i).2 i] at hi
    exact (add_left_cancel (show p i + p i = p i + 0 by rw [add_zero]; exact hi.symm))
  ext i j
  rw [Subsingleton.elim j i]
  simp [parityOpS, hp]

/-- Columns read from the tensor unit are even after any parity compatible compression. -/
theorem chart_signed_compress_even {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (p : V → ZMod 2) (A : FinSuperStarAlgebra) (J : Matrix V (Fin A.N) ℂ)
    (hp : parityOpS p * J = J * A.γ) (B : Matrix V I ℂ) (he : parityOpS p * B = B) :
    A.γ *ᵥ (Jᴴ *ᵥ fun s => ∑ t, B s t) = Jᴴ *ᵥ fun s => ∑ t, B s t := by
  have h := congrArg Matrix.conjTranspose hp
  have had : (parityOpS p)ᴴ = parityOpS p := by
    ext i j
    by_cases h' : i = j
    · subst j; simp [parityOpS]
    · simp [parityOpS, Matrix.conjTranspose_apply, h', Ne.symm h']
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, had, A.γ_herm] at h
  have hs : (fun s => ∑ t, B s t) = B *ᵥ (fun _ => 1) := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [hs, Matrix.mulVec_mulVec, ← h, Matrix.mulVec_mulVec, Matrix.mul_assoc, he, Matrix.mulVec_mulVec]

/-- Covering all algebra elements by even points rules out mixed parity. -/
theorem chart_signed_points_pure {A : FinSuperStarAlgebra} {p q : ℕ}
    (Φ : PQChart A p q) (h : ∀ y, A.γ *ᵥ y = y) : p = 0 ∨ q = 0 := by
  by_contra! hne
  let i : Fin p ⊕ Fin q := .inl ⟨0, Nat.pos_of_ne_zero hne.1⟩
  let j : Fin p ⊕ Fin q := .inr ⟨0, Nat.pos_of_ne_zero hne.2⟩
  let X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := Matrix.of fun _ _ => 1
  have hx : pqGrading p q * X * pqGrading p q = X := Φ.Φ.injective ((Φ.parity X).symm.trans (h _))
  have ht := congrArg (fun M => M i j) hx
  simp [pqGrading, gradingOp, Matrix.mul_diagonal, Matrix.diagonal_mul, pqPar,
    sgn_eq_two_ind_sub_one, X, i, j] at ht


end SymPlGH.Paper.Section15Steps

