module

public import SymPlGH.Even.Direct.GateTyped
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalForced
public import SymPlGH.Evaluation.Odd.Record.ExprMirror

/-!
# The values of typed images and the right inverses of forced maps

Lemma 14.37 (on the selected lines the map `D` is unitary between these spaces, the gate by Lemma 14.34), Lemma 13.25
(the typed images of the entries at a right lift), Lemma 13.19 (a map passing the reference is completed by the
passages of its words).

The value of the typed image of an untwisted expression is the value of the expression read through the coordinates
of the typed words (`value_typedImage`): a coupon is its typed coupon renumbered, a composite and a tensor product
keep their rules, the first arm of a tensor product read at the lift after the second. So a right inverse of the value
of an expression gives one of the value of its typed image (`value_typedImage_rightInv`). The value at the unit of a
forced expression is its value conjugated by the passages of its words (`unitOf_forced`), so a right inverse of the
value gives one of the value at the unit (`rightInvProp_of_value`): the passages of the rails are invertible on the
selected lines as soon as their matrices are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Values

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}

/-- Entries of matrices equal up to an equality of their words. -/
theorem heq_matrix_apply {w₁ w₂ w₁' w₂' : List (Fin R.letters)} (h₁ : w₁' = w₁) (h₂ : w₂' = w₂)
    {A : Matrix (WordIdx R.letterDim w₁) (WordIdx R.letterDim w₂) L.K}
    {B : Matrix (WordIdx R.letterDim w₁') (WordIdx R.letterDim w₂') L.K} (hAB : HEq A B)
    (y : WordIdx R.letterDim w₁') (x : WordIdx R.letterDim w₂') :
    A (cast (congrArg (WordIdx R.letterDim) h₁) y) (cast (congrArg (WordIdx R.letterDim) h₂) x) = B y x := by
  subst h₁ h₂
  obtain rfl := eq_of_heq hAB
  rfl

variable (I : T.CouponImage mat)

/-- **The value of the typed image of an untwisted expression** Lemma 13.25 is the value of the expression read
through the coordinates of the typed words. -/
theorem value_typedImage : ∀ (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e)
    (y : WordIdx R.letterDim (T.word v (leftLift T.σ v ρ))) (x : WordIdx R.letterDim (T.word u (leftLift T.σ u ρ))),
    Expr.value R.letterDim R.signatureMat (LiftedLetters.typedImage I ρ e h) y x =
      Expr.value T.dim mat e (T.wordEquiv v (leftLift T.σ v ρ) y) (T.wordEquiv u (leftLift T.σ u ρ) x)
  | ρ, _, _, .coupon k, _, y, x => by
      obtain ⟨Mc, hMc, hmat⟩ := I.mat_eq ρ k
      change Expr.value R.letterDim R.signatureMat (Bend.castExpr (I.input ρ k) (I.output ρ k)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k))) y x = mat k _ _
      rw [Bend.value_castExpr, hmat]
      exact (heq_matrix_apply (I.output ρ k).symm (I.input ρ k).symm hMc y x).trans (by simp)
  | ρ, _, _, .id w, _, y, x => by
      change (1 : Matrix (WordIdx R.letterDim (T.word w (leftLift T.σ w ρ)))
        (WordIdx R.letterDim (T.word w (leftLift T.σ w ρ))) L.K) y x = (1 : Matrix (WordIdx T.dim w)
          (WordIdx T.dim w) L.K) _ _
      simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  | ρ, _, _, .read a, _, y, x => by
      change (1 : Matrix (WordIdx R.letterDim (T.word [a] (leftLift T.σ [a] ρ)))
        (WordIdx R.letterDim (T.word [a] (leftLift T.σ [a] ρ))) L.K) y x = (1 : Matrix (WordIdx T.dim [a])
          (WordIdx T.dim [a]) L.K) _ _
      simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  | ρ, _, _, .comp (u := u) (v := v) (w := w) f g, h, y, x => by
      change (Expr.value R.letterDim R.signatureMat (LiftedLetters.typedImage I ρ g h.2) *
          Expr.value R.letterDim R.signatureMat (LiftedLetters.typedImage I ρ f h.1)) y x =
        (Expr.value T.dim mat g * Expr.value T.dim mat f) _ _
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [value_typedImage ρ f h.1, value_typedImage ρ g h.2]
      exact Fintype.sum_equiv (T.wordEquiv v (leftLift T.σ v ρ)) _ _ fun m => rfl
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, y, x => by
      have h1 : leftLift T.σ u' ρ = leftLift T.σ v' ρ := leftLift_eq_of_untwisted h.2 ρ
      have hl : leftLift T.σ (u ++ u') ρ = leftLift T.σ u (leftLift T.σ v' ρ) := by
        rw [leftLift_append, h1]
      have ey := T.appendEquiv_wordEquiv_symm_of_eq v v' (leftLift_append T.σ v v' ρ)
        (wordPerm_mul_leftLift T.σ v (leftLift T.σ v' ρ)).symm (T.word_tensor_out v v' ρ).symm
        (T.wordEquiv (v ++ v') (leftLift T.σ (v ++ v') ρ) y)
      have ex := T.appendEquiv_wordEquiv_symm_of_eq u u' hl (by rw [wordPerm_mul_leftLift, h1])
        (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ).symm
        (T.wordEquiv (u ++ u') (leftLift T.σ (u ++ u') ρ) x)
      rw [Equiv.symm_apply_apply, Equiv.cast_apply] at ey ex
      change Expr.value R.letterDim R.signatureMat (Bend.castExpr
        (T.word_tensor_in u u' v' (wordPerm_eq_of_untwisted g h.2) ρ) (T.word_tensor_out v v' ρ)
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1)
          (LiftedLetters.typedImage I ρ g h.2))) y x = _
      rw [Bend.value_castExpr]
      simp only [Expr.value, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      rw [ey, ex, value_typedImage _ f h.1, value_typedImage ρ g h.2]
      simp only [Equiv.apply_symm_apply]

/-- **A right inverse of the value of an expression gives one of the value of its typed image.** -/
theorem value_typedImage_rightInv (ρ : H) {u v : List (Fin n)} (e : OExpr S u v) (h : Expr.Untwisted T.σ e)
    (g : Matrix (WordIdx T.dim u) (WordIdx T.dim v) L.K) (hg : Expr.value T.dim mat e * g = 1) :
    Expr.value R.letterDim R.signatureMat (LiftedLetters.typedImage I ρ e h) *
        g.submatrix (T.wordEquiv u (leftLift T.σ u ρ)) (T.wordEquiv v (leftLift T.σ v ρ)) = 1 := by
  have hv : Expr.value R.letterDim R.signatureMat (LiftedLetters.typedImage I ρ e h) =
      (Expr.value T.dim mat e).submatrix (T.wordEquiv v (leftLift T.σ v ρ)) (T.wordEquiv u (leftLift T.σ u ρ)) := by
    ext y x
    exact value_typedImage I ρ e h y x
  rw [hv, Matrix.submatrix_mul_equiv, hg, Matrix.submatrix_one_equiv]

end Values

section Forced

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A forced map whose value has a right inverse has a right inverse at the unit** (Lemma 13.19): the value at the
unit is the value conjugated by the passages of the words, and conjugation is multiplicative. -/
theorem rightInvProp_of_value {u v : List (Fin R.letters)} (e : OExpr R.signature u v) (hF : Forced R laws e)
    (g : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim v) L.K)
    (hg : Expr.value R.letterDim R.signatureMat e * g = 1) : RightInvProp R laws u v e := by
  intro ℓ hc
  refine ⟨conjugate (wordPassage (R.refPassage laws) v) (wordPassage (R.refPassage laws) u) g, ?_⟩
  rw [unitOf_forced e ℓ hF hc, ← conjugate_mul, hg, conjugate_one]

end Forced

end SymPlGH.Record.Direct
