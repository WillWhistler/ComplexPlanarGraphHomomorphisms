module

public import SymPlGH.Paper.Separation.FixedProjections

/-!
# The quotient of the deformed block and its determinant

The block of `D` has its colours grouped into twin classes by `leftClass` and
`rightClass`, with `q` classes on each side. Choosing one colour from each
class (`leftRepresentative`, `rightRepresentative`), the quotient of the
deformed block `B(z)` is its square submatrix on the chosen colours.

Its determinant is a Laurent polynomial in `z`. After multiplying every entry
of `B(z)` by one common monomial it becomes a polynomial, `quotientDeterminant`.
It is nonzero when the core is invertible, and at a tuple with nonzero
coordinates where it does not vanish the quotient of `B(z)` is invertible.

* `quotientDeterminant_ne_zero`, `isUnit_quotient_of_eval_ne_zero`.
* `exists_fixedTopProjections_quotient_isUnit`: the data of locally constant
  top projections can be chosen so that the quotient of `B(z)` is invertible
  at every point of the open set.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix

variable {T : Type} [Fintype T]
variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

/-- One colour of each left twin class. -/
def leftRepresentative (reduced : D.HasReducedCore) : Fin q → Fin l :=
  Function.surjInv reduced.leftSurjective

/-- One colour of each right twin class. -/
def rightRepresentative (reduced : D.HasReducedCore) : Fin q → Fin r :=
  Function.surjInv reduced.rightSurjective

/-- The quotient of the deformed block: its submatrix on one colour of each
twin class. -/
def deformedQuotient (reduced : D.HasReducedCore) (exponent : Fin l → Fin r → T → ℤ)
    (z : T → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  (D.dressedLaurentFamily exponent z).submatrix (leftRepresentative D reduced)
    (rightRepresentative D reduced)

/-- The determinant of the quotient after clearing denominators: a polynomial
in `z`. -/
def quotientDeterminant (reduced : D.HasReducedCore) (exponent : Fin l → Fin r → T → ℤ) :
    MvPolynomial T ℂ :=
  ((Matrix.of (finiteLaurentClearedPolynomial (D.numberedDressedMatrix 1) exponent)).submatrix
    (leftRepresentative D reduced) (rightRepresentative D reduced)).det

theorem eval_quotientDeterminant (reduced : D.HasReducedCore)
    (exponent : Fin l → Fin r → T → ℤ) (z : T → ℂ) (live : ∀ t, z t ≠ 0) :
    MvPolynomial.eval z (quotientDeterminant D reduced exponent) =
      finiteLaurentClearingScalar exponent z ^ q * (deformedQuotient D reduced exponent z).det := by
  have mapped : ((Matrix.of (finiteLaurentClearedPolynomial (D.numberedDressedMatrix 1)
      exponent)).submatrix (leftRepresentative D reduced) (rightRepresentative D reduced)).map
        (MvPolynomial.eval z) =
      finiteLaurentClearingScalar exponent z • deformedQuotient D reduced exponent z := by
    ext i j
    exact congrFun (congrFun (finiteLaurentClearedMatrix_eval (D.numberedDressedMatrix 1)
      exponent z live) (leftRepresentative D reduced i)) (rightRepresentative D reduced j)
  unfold quotientDeterminant
  rw [RingHom.map_det, RingHom.mapMatrix_apply, mapped, Matrix.det_smul, Fintype.card_fin]

/-- The undeformed block at a left and a right colour is the left phase times
the core entry of their classes times the right phase. -/
theorem numberedDressedMatrix_one_apply (a : Fin l) (b : Fin r) :
    D.numberedDressedMatrix 1 a b =
      qbarComplexEmbedding (F.intoQbar (D.leftPhase a)) *
        F.complexEmbedding (D.core (D.leftClass a) (D.rightClass b)) *
        qbarComplexEmbedding (F.intoQbar (D.rightPhase b)) := by
  have edge : D.nativeTable (Fin.castAdd r a) (Fin.natAdd l b) =
      D.leftPhase a * D.core (D.leftClass a) (D.rightClass b) * D.rightPhase b :=
    symmetricBlock_left_right D.originalPresentation.block a b
  change qbarComplexEmbedding (F.intoQbar (D.nativeTable (Fin.castAdd r a) (Fin.natAdd l b)) *
    ((1 : Qbarˣ) : Qbar)) = _
  rw [Units.val_one, mul_one, edge, map_mul, map_mul, map_mul, map_mul]
  rfl

/-- The cleared quotient determinant is a nonzero polynomial when the core
is invertible. -/
theorem quotientDeterminant_ne_zero (reduced : D.HasReducedCore)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (exponent : Fin l → Fin r → T → ℤ) : quotientDeterminant D reduced exponent ≠ 0 := by
  intro zero
  have one : ∀ t : T, (1 : T → ℂ) t ≠ 0 := fun _ => one_ne_zero
  have value := eval_quotientDeterminant D reduced exponent 1 one
  rw [zero, map_zero] at value
  let sL := leftRepresentative D reduced
  let sR := rightRepresentative D reduced
  have hL (k : Fin q) : D.leftClass (sL k) = k := Function.surjInv_eq reduced.leftSurjective k
  have hR (k : Fin q) : D.rightClass (sR k) = k := Function.surjInv_eq reduced.rightSurjective k
  let φL (k : Fin q) : ℂ := qbarComplexEmbedding (F.intoQbar (D.leftPhase (sL k)))
  let φR (k : Fin q) : ℂ := qbarComplexEmbedding (F.intoQbar (D.rightPhase (sR k)))
  have phaseLive {x : F.K} (h : x ^ D.period = 1) : qbarComplexEmbedding (F.intoQbar x) ≠ 0 := by
    intro dead
    have x0 : x = 0 := F.intoQbar.injective (qbarComplexEmbedding.injective (by rw [dead, map_zero, map_zero]))
    rw [x0, zero_pow D.period_pos.ne'] at h
    exact zero_ne_one h
  have factor : deformedQuotient D reduced exponent 1 =
      Matrix.diagonal φL * Matrix.of (fun i j => F.complexEmbedding (D.core i j)) *
        Matrix.diagonal φR := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    change D.dressedLaurentFamily exponent 1 (sL i) (sR j) = _
    rw [D.dressedLaurentFamily_one exponent, numberedDressedMatrix_one_apply, hL, hR]
  have detLive : (deformedQuotient D reduced exponent 1).det ≠ 0 := by
    rw [factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact Finset.prod_ne_zero_iff.mpr fun k _ => phaseLive (D.leftPhase_pow (sL k))
    · exact (Matrix.isUnit_iff_isUnit_det _).mp invertible |>.ne_zero
    · exact Finset.prod_ne_zero_iff.mpr fun k _ => phaseLive (D.rightPhase_pow (sR k))
  exact mul_ne_zero (pow_ne_zero _ (finiteLaurentClearingScalar_ne_zero exponent 1 one)) detLive
    value.symm

/-- Where the cleared quotient determinant does not vanish, at a tuple with
nonzero coordinates, the quotient of the deformed block is invertible. -/
theorem isUnit_quotient_of_eval_ne_zero (reduced : D.HasReducedCore)
    (exponent : Fin l → Fin r → T → ℤ) {z : T → ℂ} (live : ∀ t, z t ≠ 0)
    (generic : MvPolynomial.eval z (quotientDeterminant D reduced exponent) ≠ 0) :
    IsUnit (deformedQuotient D reduced exponent z) := by
  rw [eval_quotientDeterminant D reduced exponent z live] at generic
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul generic))

/-- **Locally constant top projections, with an invertible quotient.** Under
the hypotheses of `nonempty_fixedTopProjections`, the data can be chosen with
the cleared quotient determinant as the avoided polynomial; then on the whole
open set the quotient of `B(z)` is invertible. -/
theorem exists_fixedTopProjections_quotient_isUnit [Nonempty (Fin l)] [Nonempty (Fin r)]
    (exponent : Fin l → Fin r → T → ℤ)
    (legal : ∀ z : T → Qbarˣ, D.RespectsActualCrossRelations (laurentDresser exponent z))
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) :
    ∃ X : FixedTopProjections (D.dressedLaurentFamily exponent)
        (quotientDeterminant D reduced exponent),
      ∀ z ∈ X.U, IsUnit (deformedQuotient D reduced exponent z) := by
  obtain ⟨X⟩ := nonempty_fixedTopProjections D exponent legal reduced zeroFree invertible notHard
    (quotientDeterminant D reduced exponent) (quotientDeterminant_ne_zero D reduced invertible exponent)
  exact ⟨X, fun z hz => isUnit_quotient_of_eval_ne_zero D reduced exponent (X.live z hz) (X.generic z hz)⟩

end SymPlGH.Paper
