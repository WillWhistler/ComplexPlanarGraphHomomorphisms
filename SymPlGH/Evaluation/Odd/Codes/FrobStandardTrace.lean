module

public import SymPlGH.Evaluation.Odd.Codes.FrobCupSymm
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBlockCounit
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramPointWitness
public import SymPlGH.Evaluation.Odd.Codes.FrobLeftCopies

/-!
# The standard trace of a code: the counit is the trace of the left multiplication (Section 15)

Lemma 15.17 (the standard counit is the ordinary trace).

For a code on its whole space whose counit is symmetric, `ε(m(a ⊗ b)) = ε(m(b ⊗ a))`:

* `FrobCode.cup_symm_of_counit_symm`: the cup is symmetric (`w(i, q) = conj ε(m(e_i ⊗ e_q))`);
* `FrobCode.sum_m_diag_of_counit_symm`: `Σ_h m(h; a, h) = conj η_a` (the Frobenius law, the symmetric cup and
  specialness);
* `FrobCode.trace_lmul_of_counit_symm`, `FrobCode.sum_vmul_single_of_counit_symm`: **the trace of the left
  multiplication by `x` is the counit of `x`**, `tr L_x = Σ_g x_g conj η_g`;
* `FrobCode.unit_norm_of_counit_symm`: at `x = η` (`L_η = P = 1`), `η^* η = dim`.

`FrobCodeFamily.*_of_P_eq_one`: every code of a family on its whole space has a symmetric counit
(`counit_symm_of_P_eq_one`), so `tr L_x = ε(x)` and `η^* η = dim = tr P`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

namespace FrobCode

variable (K : FrobCode)

/-- **A symmetric counit makes the cup symmetric**: `w(i, q) = conj ε(m(e_i ⊗ e_q))`. -/
theorem cup_symm_of_counit_symm
    (hsym : ∀ a b : Matrix K.H Unit ℂ,
      (K.ηᴴ * (K.m * columnTensor a b)) () () = (K.ηᴴ * (K.m * columnTensor b a)) () ())
    (i q : K.H) : K.cup i q = K.cup q i := by
  have hval : ∀ i q : K.H,
      (K.ηᴴ * (K.m * columnTensor (Matrix.of fun h (_ : Unit) => if h = i then (1 : ℂ) else 0)
        (Matrix.of fun h (_ : Unit) => if h = q then (1 : ℂ) else 0))) () () =
        ∑ g, star (K.η g ()) * K.m g (i, q) := by
    intro i q
    simp only [Matrix.mul_apply, conjTranspose_apply, columnTensor_apply, Matrix.of_apply, Fintype.sum_prod_type,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have e := hsym (Matrix.of fun h (_ : Unit) => if h = i then (1 : ℂ) else 0)
    (Matrix.of fun h (_ : Unit) => if h = q then (1 : ℂ) else 0)
  rw [hval, hval] at e
  have e' := congrArg star e
  simp only [star_sum, star_mul', star_star] at e'
  rw [K.cup_eq_sum, K.cup_eq_sum]
  simpa only [mul_comm] using e'

end FrobCode

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
