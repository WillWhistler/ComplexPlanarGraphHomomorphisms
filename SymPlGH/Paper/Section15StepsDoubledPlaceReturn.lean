module

public import SymPlGH.Paper.Section15StepsStringsTransferIota
public import SymPlGH.Paper.Section15StepsStringsCorner

/-!
# Lemma 15.61: the projection of a string of one letter returning to a place of two numbers

With lists adjoined, at a place `c = (𝔩, 𝔯)` with the labels `a` at `𝔩` and `b` at `𝔯`, both carried by the point
flips, the projection of the string `Y` returning to the place is

  `l(p_c) r(p_c) = L_{p_c} ⊗ B_𝔯(b, b)^* B_𝔩(a, a)^*`,

`B_𝔦` the passage of the code of the number `𝔦` through `Y` (`returnProj_place₂`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {F : CodeFamily Bool} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The projection of a string of one letter returning to a place of two numbers**: at labels carried by the point
flips, `l(p_c) r(p_c) = L_{p_c} ⊗ B_𝔯(b, b)^* B_𝔩(a, a)^*`. -/
theorem returnProj_place₂ {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier Y) (l r : Fin N) (a : F.X (sort l))
    (b : F.X (sort r)) (flipsL : F.PointFlips (sort l) a) (flipsR : F.PointFlips (sort r) b) :
    returnProj F sort P (place F sort l r a b) =
      listLeft F sort (place F sort l r a b) ⊗ₖ
        ((passageBlock (P.pass (sort r)) b b)ᴴ * (passageBlock (P.pass (sort l)) a a)ᴴ) := by
  have hLp : listLeft F sort (place F sort l r a b) =
      listLeft F sort (placeOne F sort l a) * listLeft F sort (placeOne F sort r b) := listLeft_mul F sort _ _
  have step1 : adjLeft (Y := Y) F sort (place F sort l r a b) * adjRight F sort P (placeOne F sort r b) =
      listLeft F sort (place F sort l r a b) ⊗ₖ (passageBlock (P.pass (sort r)) b b)ᴴ := by
    have h := returnProj_place sort P r b flipsR
    rw [returnProj] at h
    rw [show adjLeft (Y := Y) F sort (place F sort l r a b) =
        adjLeft F sort (placeOne F sort l a) * adjLeft F sort (placeOne F sort r b) from adjLeft_mul F sort _ _,
      Matrix.mul_assoc, h, adjLeft, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← hLp]
  have hgrad : ∀ x : F.X (sort l), listLeft F sort (place F sort l r a b) * gradR F sort l x =
      if x = a then listLeft F sort (place F sort l r a b) else 0 := by
    intro x
    rw [hLp, Matrix.mul_assoc, listLeft_listRight_comm, ← Matrix.mul_assoc, placeOne_central F sort l a flipsL,
      ← listRight_mul, frameProd_listGamma_placeOne F sort l a x flipsL]
    by_cases hx : x = a
    · rw [if_pos hx, if_pos hx]
    · rw [if_neg hx, if_neg hx, listRight_zero, Matrix.zero_mul]
  rw [returnProj, place, adjRight_mul, ← place, ← Matrix.mul_assoc, step1, adjRight_grad, gradMat, Matrix.mul_sum]
  have term : ∀ x : F.X (sort l),
      (listLeft F sort (place F sort l r a b) ⊗ₖ (passageBlock (P.pass (sort r)) b b)ᴴ) *
        (gradR F sort l x ⊗ₖ (passageBlock (P.pass (sort l)) a x)ᴴ) =
      if x = a then listLeft F sort (place F sort l r a b) ⊗ₖ
        ((passageBlock (P.pass (sort r)) b b)ᴴ * (passageBlock (P.pass (sort l)) a a)ᴴ) else 0 := by
    intro x
    rw [← Matrix.mul_kronecker_mul, hgrad x]
    by_cases hx : x = a
    · subst hx; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hx, if_neg hx, Matrix.zero_kronecker]
  rw [Finset.sum_congr rfl fun x _ => term x, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

end SymPlGH.Paper.Section15Steps
