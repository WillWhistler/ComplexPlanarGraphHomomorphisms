module

public import SymPlGH.Evaluation.Odd.Record.RowsEvalEq
public import SymPlGH.Even.Direct.Route.RouteTypedImage

/-!
# The full rows at lifts of the untwisted expressions

Lemmas 14.37 and 13.25. Every node of an untwisted expression has
the trivial twist (`nodeTwist_eq_one_of_untwisted`), and its value at the unit is that of its typed image renumbered
by the coordinates of the typed words (`LiftedLetters.liftUnitOf_typedImage`). At the twist `1` of the input line,
for any label of the move, the full row at lifts of an untwisted expression is the full row of the datum of its typed
image between the selected words of its two selected words at their left lifts (`WordLines.fullRowOfL_typedImage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

/-- **The row at lifts of an untwisted expression at the twist `1`** is the row of the datum of its typed image
between the selected words at the left lifts. -/
theorem trueRowL_typedImage (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act)
    (I : LiftedLetters.CouponImage T mat) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (hU : Expr.Untwisted T.σ e) (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (tu tv : TSel readers)
    (eu : tu.letters = u) (ev : tv.letters = v) (b c : Fin M.blocks) (j : Fin (M.size b)) (b' c' : Fin M.blocks)
    (j' : Fin (M.size b')) (k' : Fin (M.size c')) :
    W.trueRowL T readers hreaders mat A hsize ρ e ℓ h 1 tu tv eu ev b c j b' c' j' k' =
      W.trueRow hsize (LiftedLetters.typedImage I ρ e hU) (LiftedLetters.typedLabel I readers hreaders ρ e hU ℓ) h
        (T.selWord readers hreaders tu (leftLift T.σ u ρ)) (T.selWord readers hreaders tv (leftLift T.σ v ρ))
        (T.letters_selWord readers hreaders tu _ eu) (T.letters_selWord readers hreaders tv _ ev) b c j b' c' j'
        k' := by
  unfold trueRowL trueRow coefOfL
  congr 1
  funext q
  have hU' := LiftedLetters.liftUnitOf_typedImage I laws readers hreaders A hA.one ρ e hU ℓ
  have hx : ((R.slotAction h * A 1) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) *ᵥ
      W.castLineL T readers hreaders tu (leftLift T.σ u ρ * 1) eu b c j ⟨0, hsize c⟩ =
      fun p => ((R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim (T.word u (leftLift T.σ u ρ)))
        (WordIdx R.letterDim (T.word u (leftLift T.σ u ρ))) L.K)) *ᵥ
          W.castLine (T.selWord readers hreaders tu (leftLift T.σ u ρ))
            (T.letters_selWord readers hreaders tu _ eu) b c j ⟨0, hsize c⟩)
        (p.1, (T.wordEquiv u (leftLift T.σ u ρ)).symm p.2) := by
    rw [hA.one, Matrix.mul_one, mul_one]
    exact kron_one_mulVec_comp _ _ _
  change (R.liftUnitOf laws T.dim T.σ (T.passage laws) mat A readers (T.liftedReader readers hreaders) ρ e ℓ *ᵥ
    _) _ = _
  rw [hx, hU', show (renumRow (T.wordEquiv v (leftLift T.σ v ρ)).symm : R.Reg × WordIdx T.dim v → _) =
      ⇑((Equiv.refl R.Reg).prodCongr (T.wordEquiv v (leftLift T.σ v ρ)).symm) from rfl,
    show (renumRow (T.wordEquiv u (leftLift T.σ u ρ)).symm : R.Reg × WordIdx T.dim u → _) =
      ⇑((Equiv.refl R.Reg).prodCongr (T.wordEquiv u (leftLift T.σ u ρ)).symm) from rfl,
    Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- **The full row at lifts of an untwisted expression at the twist `1`** is the full row of
the datum of its typed image between the selected words at the left lifts, for any label of the move. -/
theorem fullRowOfL_typedImage (hsize : ∀ b, 0 < M.size b) (hA : TwistLaws R A act)
    (I : LiftedLetters.CouponImage T mat) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (hU : Expr.Untwisted T.σ e) (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms) (tu tv : TSel readers)
    (eu : tu.letters = u) (ev : tv.letters = v) (c : Fin M.blocks) :
    W.fullRowOfL T readers hreaders mat A hsize ρ e ℓ h 1 tu tv eu ev c =
      W.fullRowOf hsize (LiftedLetters.typedImage I ρ e hU) (LiftedLetters.typedLabel I readers hreaders ρ e hU ℓ) h
        (T.selWord readers hreaders tu (leftLift T.σ u ρ)) (T.selWord readers hreaders tv (leftLift T.σ v ρ))
        (T.letters_selWord readers hreaders tu _ eu) (T.letters_selWord readers hreaders tv _ ev) c := by
  funext q
  exact W.trueRowL_typedImage T readers hreaders hsize hA I ρ e hU ℓ h tu tv eu ev _ _ _ _ _ _ _

end WordLines

end SymPlGH.Evaluation.Odd.Record
