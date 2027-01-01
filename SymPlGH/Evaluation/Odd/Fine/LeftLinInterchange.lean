module

public import SymPlGH.Evaluation.Odd.Fine.ColInduce

/-!
# A map commuting with the right multiplications passes a left-linear map (Lemma 13.19)

Lemma 13.19 (the opening `K ⊗ Y`; maps of the opened category commute with the left multiplications).

* `interchange_of_leftLin`: **a map `g` of the reference beside two carriers that commutes with the right
  multiplications passes a left-linear map `V` of the reference beside two others**, entrywise: the blocks of `V` are
  right multiplications (`eq_frobRight_of_comm`), and the blocks of `g` commute with them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

section Interchange

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

include laws in
/-- **A map commuting with the right multiplications passes a left-linear map**, entrywise. -/
theorem interchange_of_leftLin {Hc Wc : Type} [Fintype Hc] [DecidableEq Hc] [Fintype Wc] [DecidableEq Wc]
    (V : Matrix (X × Z) (X × Y) ℂ) (hV : LeftLin m V) (g : Matrix (Wc × X) (Hc × X) ℂ)
    (hg : ∀ b : Matrix X Unit ℂ, g * ((1 : Matrix Hc Hc ℂ) ⊗ₖ frobRight m b) =
      ((1 : Matrix Wc Wc ℂ) ⊗ₖ frobRight m b) * g)
    (w : Wc) (h : Hc) (x : X) (z : Z) (x₀ : X) (y : Y) :
    ∑ x' : X, V (x, z) (x', y) * g (w, x') (h, x₀) = ∑ x' : X, g (w, x) (h, x') * V (x', z) (x₀, y) := by
  set B := blockAt V z y with hBdef
  have hB : B = frobRight m (B * η) := eq_frobRight_of_comm laws B (blockAt_comm hV z y)
  set G : Matrix X X ℂ := Matrix.of fun u u' => g (w, u) (h, u') with hGdef
  have hG : G * frobRight m (B * η) = frobRight m (B * η) * G := by
    ext u u'
    have e := congrFun (congrFun (hg (B * η)) (w, u)) (h, u')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at e
    simpa [hGdef, Matrix.mul_apply] using e
  rw [← hB] at hG
  have e := congrFun (congrFun hG x) x₀
  simp only [Matrix.mul_apply, hGdef, hBdef, blockAt, Matrix.of_apply] at e
  exact e.symm

end Interchange

end SymPlGH.Evaluation.Odd.Fine
