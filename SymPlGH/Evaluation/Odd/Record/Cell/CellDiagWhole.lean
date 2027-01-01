module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagRefIncl

/-!
# The pin-constant inclusion of a whole copy (Lemma 15.17)

Lemma 15.17 (`F_R(X_)` is the sum over the position pairs of the whole transported copies;
the reference inclusion fills the new slots with units).

On pins `Tp` times fibres `W`, a map `ι : Fin k → W` gives the **pin-constant inclusion** `pinConst ι`, the same copy
`ι` at every pin. For the code of a bundle of reads (`BundleCodeReads`):

* its Gram cut by any pin is `ιᴴ ι` (`pinConst_gram`); for a stack of copies `G t` at the pins it is `(G t)ᴴ G t`
  (`pinStack_gram`);
* the balancing `J` carries two pin-constant inclusions to the pin-constant inclusion of their product, since the
  point actions sum to one (`J_pinConst`);
* a matrix commuting with the pin cuts is diagonal in the pins and carries a pin-constant inclusion to the stack of its
  pin blocks (`mul_pinConst_of_comm`);
* hence the product of the code carries `pinConst ι ⊗ pinConst ι` to `pinConst ι · m₀` when every pin block of the
  product carries `ι ⊗ ι` to `ι m₀` (`code_m_pinConst`), and the unit of the code is `pinConst ι · η₀` when every pin
  block of the unit is `ι η₀` (`code_η_pinConst`);
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  Word
open scoped Kronecker

/-- Products of rectangular matrices. -/
local notation:70 a:70 " ⬝ " b:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid a b

section Const

variable {Tp W : Type} [Fintype Tp] [DecidableEq Tp] [Fintype W] [DecidableEq W] {K : Type}

/-- **A matrix commuting with the pin cuts is diagonal in the pins.** -/
theorem pinCut_diag_of_comm {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {N : Matrix (Tp × A) (Tp × B) ℂ} (h : ∀ t, N ⬝ pinCut B t = pinCut A t ⬝ N) (t : Tp) (y : A) (s : Tp) (z : B)
    (hs : s ≠ t) : N (t, y) (s, z) = 0 := by
  have e := congrFun (congrFun (h s) (t, y)) (s, z)
  simp only [Matrix.mul_apply, pinCut_apply, Fintype.sum_prod_type] at e
  simp only [Ne.symm hs, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero] at e
  have e2 : (∑ x : Tp, ∑ x₁ : B, if (x = s ∧ x₁ = z) ∧ x = s then N (t, y) (x, x₁) else 0) = N (t, y) (s, z) := by
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single z]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun x₁ _ => by simp [hb]
    · simp
  simpa using e2.symm.trans (by simpa using e)

end Const

/-! ### The code of a bundle of reads on a pin-constant inclusion -/

section Reads

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (R : BundleCodeReads X Y)

/-- The unit commutes with the pin cuts. -/
theorem U_comm_pinCut (t : X) :
    R.U ⬝ pinCut Unit t = pinCut Y t ⬝ R.U := by
  have h := R.U_left t
  rw [leftMulR_single_kron, leftMulR_single_kron] at h
  exact h

end Reads

end SymPlGH.Evaluation.Odd.Record
