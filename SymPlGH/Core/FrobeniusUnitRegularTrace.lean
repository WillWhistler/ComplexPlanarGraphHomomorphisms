module

public import SymPlGH.Core.FrobeniusCupRepresentation
public import SymPlGH.Core.AntilinearInvolutionNorm

/-!
# The normalized unit functional is the regular trace

The Frobenius cup is symmetric when its squared norm
is the rank of the support. Its one-leg contraction
is then the support projection. Sliding a left action
through comultiplication reads its trace against the cup.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {X : Type*} [Fintype X] [DecidableEq X]

local notation "I" => (1 : Matrix X X ℂ)

private theorem cup_left_action_apply (c : Matrix (X × X) Unit ℂ)
    (T : Matrix X X ℂ) (i j : X) :
    ((T ⊗ₖ I) * c) (i, j) () = ∑ k, T i k * c (k, j) () := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single j]
  · change T i k * I j j * c (k, j) () = _
    simp
  · intro l _ h
    change T i k * I j l * c (k, l) () = 0
    simp [Ne.symm h]
  · simp

private theorem cup_left_action_trace (c : Matrix (X × X) Unit ℂ)
    (D T : Matrix X X ℂ) (reshape : ∀ i j, c (i, j) () = D i j) :
    (cᴴ * ((T ⊗ₖ I) * c)) () () = (T * (D * Dᴴ)).trace := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.trace, Matrix.diag]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j, star (D i j) * (∑ k, T i k * D k j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [reshape]
      have read := cup_left_action_apply c T i j
      simp only [Matrix.mul_apply, Fintype.sum_prod_type] at read
      rw [read]
      simp only [reshape]
    _ = ∑ j, ∑ k, T i k * (D k j * star (D i j)) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

/-- On the support of a normalized special dagger Frobenius
algebra, evaluating a point against the unit gives the trace of
its left multiplication on the represented space. -/
theorem frobeniusUnitValue_eq_leftTrace
    {m : Matrix X (X × X) ℂ} {P : Matrix X X ℂ} {η : Matrix X Unit ℂ}
    (laws : SpecialDaggerFrobeniusMatrix m η P)
    (adj : Pᴴ = P) (output : P * m = m) (left : m * (P ⊗ₖ I) = m)
    (right : m * (I ⊗ₖ P) = m) (keepUnit : P * η = η)
    (unitNorm : (ηᴴ * η) () () = P.trace)
    (a : Matrix X Unit ℂ) (keep : P * a = a) :
    (ηᴴ * a) () () = (frobeniusLeftAction m a).trace := by
  let D := frobeniusCupMatrix m η
  let c := mᴴ * η
  let L := frobeniusLeftAction m a
  have twice : D * D.map star = P := frobeniusCupMatrix_mul_conjugate m η laws adj output left right
  have norm : (Dᴴ * D).trace = P.trace := (frobeniusCupMatrix_normSq m η laws.special keepUnit).trans unitNorm
  have symmetric := antilinearInvolution_matrix_symmetric D P adj twice norm
  have gram := antilinearInvolution_matrix_gram D P adj twice norm
  have reshape (i j : X) : c (i, j) () = D i j := by
    change D j i = D i j
    exact congrArg (fun M : Matrix X X ℂ => M j i) symmetric
  have pull : mᴴ * L = (L ⊗ₖ I) * mᴴ :=
    frobeniusLeftAction_pull_comultiplication a laws adj output left right
  have act : L * η = a := (frobeniusLeftAction_at_unit m a η P laws.rightUnit).trans keep
  have capCup : cᴴ * (mᴴ * a) = ηᴴ * a := by
    change (mᴴ * η)ᴴ * (mᴴ * a) = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc (ηᴴ) m,
      ← Matrix.mul_assoc m, laws.special, keep]
  have read : mᴴ * a = (L ⊗ₖ I) * c := by
    rw [← act, ← Matrix.mul_assoc mᴴ, pull, Matrix.mul_assoc]
  calc
    _ = (cᴴ * (mᴴ * a)) () () := congrArg (fun M : Matrix Unit Unit ℂ => M () ()) capCup.symm
    _ = (cᴴ * ((L ⊗ₖ I) * c)) () () := by rw [read]
    _ = (L * (D * Dᴴ)).trace := cup_left_action_trace c D L reshape
    _ = _ := by rw [gram, (frobeniusLeftAction_supported m a P output right).2]

end SymPlGH.CopyPartition
