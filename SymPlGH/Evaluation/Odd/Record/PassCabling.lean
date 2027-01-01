module

public import SymPlGH.Evaluation.Odd.Record.PassValues

/-!
# The cabling of the passage coefficients

Lemma 15.24 and its proof (for the passage coefficients over two receivers one first reconstructs
at their intervening cut, passes each `g'_l` across the second receiver, and extracts the final row; cabling
gives `Π^{12}_{hk}(v₁ ⊗_R v₂) = ∑_l Π^1_{lk}(v₁) ⊗_R Π^2_{hl}(v₂)`, and it is the whole sum that respects
balance).

* `ocomp_otensor_of_chain`: a passage of a state tensored with a column is computed from its chain form.
* `passN_state_frame`, `passN_state_unitVec`: the passage of `g ⊗ x` expands in the frame `g'_t` (the reconstruction
  at a cut) and in the coordinate values `1 ⊗ e_t` (the extraction of the final row).
* `passCoeff_append` (B4): **the hatted receiver rule**
  `N(Π^{ν₁ν₂}_t (X₁ ⋆ X₂)) = ∑_{t'} N(Π^{ν₁}_{t'} X₁) ⋆ N(Π^{ν₂}(g'_{t'})_t X₂)` for right-linear `X₁`, `X₂`, the second
  passage carrying the frame vector `g'_{t'}`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The tensor product of the left extensions of two columns is the left extension of their chain composite. -/
theorem otensor_leftExtend_leftExtend {w₁ w₂ : List (Fin R.letters)}
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim w₁) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim w₂) (R.Reg × Unit) L.K) :
    otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] w₁) (leftExtend (R.regAlgebra laws) X₂ : R.OMap [] w₂) =
      leftExtend (R.regAlgebra laws) (R.chainComp X₁ X₂) := by
  rw [chainComp_eq_atUnit (laws := laws) X₁ X₂]
  exact R.eq_leftExtend_atUnit laws (leftLinear_otensor laws _ _)

/-- **A passage of a state tensored with a column, from its chain form**: if `F (h ⋆ X) = ∑_i Y_i ⋆ k_i` on columns,
then `F ∘ (h ⊗ x) = ∑_i y_i ⊗ k_i` with `x`, `y_i` the left extensions of `X`, `Y_i`. -/
theorem ocomp_otensor_of_chain {u w v₁ v₂ : List (Fin R.letters)} {ι : Type} [Fintype ι]
    (F : R.OMap (u ++ w) (v₁ ++ v₂)) (hF : R.LeftLinear F) (h : R.OMap [] u) (hh : R.LeftLinear h)
    (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (Y : ι → Matrix (R.Reg × WordIdx R.letterDim v₁) (R.Reg × Unit) L.K) (k : ι → R.OMap [] v₂)
    (hk : ∀ i, R.LeftLinear (k i))
    (hc : atUnit (R.regAlgebra laws) F * R.chainComp (atUnit (R.regAlgebra laws) h) X =
      ∑ i, R.chainComp (Y i) (atUnit (R.regAlgebra laws) (k i))) :
    ocomp laws F (otensor laws h (leftExtend (R.regAlgebra laws) X : R.OMap [] w)) =
      ∑ i, otensor laws (leftExtend (R.regAlgebra laws) (Y i) : R.OMap [] v₁) (k i) := by
  have hl : R.LeftLinear (ocomp laws F (otensor laws h (leftExtend (R.regAlgebra laws) X : R.OMap [] w))) :=
    R.leftLinear_compNode laws hF _
  have hhx : atUnit (R.regAlgebra laws) (otensor laws h (leftExtend (R.regAlgebra laws) X : R.OMap [] w)) =
      R.chainComp (atUnit (R.regAlgebra laws) h) X := by
    rw [chainComp_eq_atUnit (laws := laws), ← R.eq_leftExtend_atUnit laws hh]
  have ha : atUnit (R.regAlgebra laws) (ocomp laws F (otensor laws h (leftExtend (R.regAlgebra laws) X : R.OMap [] w))) =
      ∑ i, R.chainComp (Y i) (atUnit (R.regAlgebra laws) (k i)) :=
    (atUnit_compNode _ F _).trans ((congrArg (atUnit (R.regAlgebra laws) F * ·) hhx).trans hc)
  calc ocomp laws F (otensor laws h (leftExtend (R.regAlgebra laws) X : R.OMap [] w))
      = leftExtend (R.regAlgebra laws) (∑ i, R.chainComp (Y i) (atUnit (R.regAlgebra laws) (k i))) := by
        rw [← ha]
        exact R.eq_leftExtend_atUnit laws hl
    _ = _ := by
        rw [Expr.leftExtend_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← otensor_leftExtend_leftExtend laws, ← R.eq_leftExtend_atUnit laws (hk i)]

/-- The left extension of a column read on an equal word is the cast of the left extension. -/
theorem leftExtend_submatrix_cast {w w' : List (Fin R.letters)} (h : w' = w)
    (X : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K) :
    (leftExtend (R.regAlgebra laws) (X.submatrix (Equiv.prodCongr (Equiv.refl R.Reg)
      (Equiv.cast (congrArg (WordIdx R.letterDim) h))) id) : R.OMap [] w') =
      ocast R rfl h.symm (leftExtend (R.regAlgebra laws) X : R.OMap [] w) := by
  subst h
  rfl

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The reconstruction at a cut, on states** (Section 15): `passN ∘ (g ⊗ x) = ∑_t y_t ⊗ g'_t`. -/
theorem passN_state_frame (U : List (Fin V.pieces)) (a : Fin V.pieces) {g : R.OMap [] (R.jflat V.base [a])}
    (hg : V.IsOE [a] g) (X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (hX : R.RightLinVec laws X) :
    ocomp laws (V.passN U [a]) (otensor laws g (leftExtend (R.regAlgebra laws) X : R.OMap [] (U.map V.base))) =
      ∑ t, otensor laws (leftExtend (R.regAlgebra laws) (renew laws (U.map V.base) (V.passCoeff U a g t * X)) :
        R.OMap [] (U.map V.base)) (V.frameSt a t) :=
  ocomp_otensor_of_chain laws (V.passN U [a]) (V.obimod_passN U [a]).1 g hg.1 X _ _ (fun t => (V.isOE_frameSt a t).1)
    (V.passN_stIn_frame U a hg X hX)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
