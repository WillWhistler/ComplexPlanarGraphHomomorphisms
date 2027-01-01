module

public import SymPlGH.Problem.Field.FieldClassInclusion
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# A class isometry into a positive word

A class column is copied in every output position. The
ordered word has the same column Gram as the original
inclusion whenever the word has positive length.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope

open scoped Matrix Classical

variable {C A : Type*} [Fintype C] [Fintype A] [DecidableEq A]

omit [Fintype C] [Fintype A] [DecidableEq A] in
/-- Tensor the same class column on every port of the word. -/
def repeatedClassInclusion (J : Matrix C A ℂ) (m : ℕ) : Matrix (Fin m → C) A ℂ :=
  Matrix.of fun out a => ∏ i, J (out i) a

omit [Fintype A] in
/-- A positive ordered power of an isometric class chart is
isometric on the matching diagonal classes. -/
theorem repeatedClassInclusion_isometry (J : Matrix C A ℂ) (iso : Jᴴ*J=1) (n : ℕ) :
    (repeatedClassInclusion J (n+1))ᴴ * repeatedClassInclusion J (n+1) = 1 := by
  ext a b
  have read : ((repeatedClassInclusion J (n+1))ᴴ * repeatedClassInclusion J (n+1)) a b =
      ((Jᴴ*J) a b)^(n+1) := by
    rw [Matrix.mul_apply]
    simp only [repeatedClassInclusion,Matrix.conjTranspose_apply,Matrix.of_apply,star_prod,
      ← Finset.prod_mul_distrib]
    calc
      _ = ∏ _ : Fin (n+1), (∑ c : C, star (J c a) * J c b) :=
        (Fintype.prod_sum (fun (_ : Fin (n+1)) (c : C) => star (J c a) * J c b)).symm
      _ = _ := by
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [read,iso]
  by_cases same : a = b
  · subst b
    simp only [Matrix.one_apply_eq,one_pow]
  · rw [Matrix.one_apply_ne same,zero_pow (Nat.succ_ne_zero n)]

end SymPlGH.Envelope
