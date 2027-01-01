module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal
public import SymPlGH.Evaluation.Odd.Record.PassageWord

/-!
# A central cut passing a word on the range of a projection

Lemma 15.17 (minimal available projections `h ≤ p`, `k ≤ q` correspond bijectively by `h Y = Y k`; the left
endomorphism algebra of a word of pieces is graded-simple on each verifying component; the projection rule).

A verification component `e` need not pass a physical letter: through a piece `Y` it is carried to the
transported support `k` with `e Y = Y k`. On the letter algebra `H_Y = Y Y^v` the two supports are both
`e`, so `e` passes the range of the projection onto `H_Y`. `PassesOn Lz P Q` (defined with the verification data) states this
for a projection `Q` on `F(u)`: the left cut by `Lz` on the range of `Q`, read through the inverse passage of
`u`, is the right cut. It follows from `Passes` (`passesOn_of_passes`); for maps compressed by `Q` it
is enough for the cut to pass the second factor of a tensor product (`otensor_ocut_right_on`).

The right cut `rcut k f` multiplies the output on the right by `k` (the tensor product with `k` on the
empty word). Across a balanced tensor product a right cut of the first factor is the left cut of the
second (`otensor_rcut_left`): `(f k) ⊗ g = f ⊗ (k g)`, with no passing condition.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

variable (laws : R.Laws)

/-- **The cut passes the second factor of a tensor product** when it passes the first source on the
range of a projection compressing the first factor. -/
theorem otensor_ocut_right_on {u v u' v' : List (Fin R.letters)} {z : R.Reg → L.K} (hzc : R.IsCentral z)
    (Q : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K)
    (hz : PassesOn (R.leftMul z) (wordPassage (R.refPassage laws) u) Q) (f : R.OMap u v) (f' : R.OMap u' v')
    (hfQ : atUnit (R.regAlgebra laws) f = atUnit (R.regAlgebra laws) f * Q)
    (hf : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v)
        (WordIdx R.letterDim v) L.K)) * atUnit (R.regAlgebra laws) f =
      atUnit (R.regAlgebra laws) f * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) :
    otensor laws f (ocut R z f') = ocut R z (otensor laws f f') := by
  rw [otensor, otensor, tensorNode, tensorNode, R.leftExtend_submatrix laws, R.leftExtend_submatrix laws,
    ocut_leftExtend laws hzc]
  congr 1
  have hfz : (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
      atUnit (R.regAlgebra laws) f = atUnit (R.regAlgebra laws) f *
        (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) := hf z
  have key : atUnit (R.regAlgebra laws) f * ((wordPassage (R.refPassage laws) u).cinv *
      ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ R.leftMul z)) =
      (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
        atUnit (R.regAlgebra laws) f * (wordPassage (R.refPassage laws) u).cinv := by
    unfold PassesOn at hz
    set A := atUnit (R.regAlgebra laws) f
    set C := (wordPassage (R.refPassage laws) u).cinv
    calc A * (C * ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ R.leftMul z))
        = A * (Q * C * ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ R.leftMul z)) := by
          conv_lhs => rw [hfQ]
          simp only [Matrix.mul_assoc]
      _ = A * (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) * (Q * C) := by
          rw [← hz, Matrix.mul_assoc]
      _ = (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) * (A * Q) * C := by
          rw [← hfz]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hfQ]
  rw [tensorConj_eq, tensorConj_eq, atUnit_ocut, ← onSecond_mul, onSecond_kron_eq_kronFirst,
    ← Matrix.mul_assoc (onFirst _ _) (kronFirst _ _), onFirst_mul_kronFirst,
    Matrix.mul_assoc (atUnit _ f), key,
    Matrix.mul_assoc (R.leftMul z ⊗ₖ _), onFirst_leftMul, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]
  exact kron_one_mul_submatrix z _ _ _

/-- **A right cut of the first factor is the left cut of the second**: `(f k) ⊗ g = f ⊗ (k g)`. -/
theorem otensor_rcut_left {u v u' v' : List (Fin R.letters)} {k : R.Reg → L.K} (hk : R.IsCentral k)
    (f : R.OMap u v) (g : R.OMap u' v') (hg : R.LeftLinear g) :
    otensor laws (rcut laws k f) g = otensor laws f (ocut R k g) := by
  apply eq_of_heq
  have h1 : HEq (otensor laws (rcut laws k f) g) (otensor laws (otensor laws f (ocut R k (oid laws []))) g) :=
    heq_otensor (List.append_nil u).symm (List.append_nil v).symm rfl rfl (heq_ocast _ _ _) HEq.rfl
  refine h1.trans ?_
  rw [otensor_assoc laws, otensor_ocut_left laws hk, oid_nil_otensor laws _ hg]
  exact heq_ocast _ _ _

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
