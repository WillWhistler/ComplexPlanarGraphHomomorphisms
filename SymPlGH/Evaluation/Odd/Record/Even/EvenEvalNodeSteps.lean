module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalHandles

/-!
# The composite and tensor steps on full rows of expressions

Lemma 14.37. For a consistent composite or tensor product of line expressions
whose arms keep the selected parts (`KeepsSel`) and whose full row lies in the lines, the composite step (`compE`) and the tensor step (`tensE`) of entries
representing the full rows of the two arms represent the full row of the node (`compE_rep`,
`tensE_rep`). These are the steps of the evaluator, stated for arbitrary arms; the handles of the folds
over long words apply them to the split of a fold at a concatenation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- **The composite step represents the full row of a composite.** -/
theorem compE_rep (W : WordLines M) (T : EvenTables M hsize Λ val)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {u v w : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature v w)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g)) (hc : R.ConsistentNode laws (Expr.comp f g) ℓ)
    (hsf : KeepsSel laws couponOut f) (hsg : KeepsSel laws couponOut g)
    (hl : LineExpr M (Expr.comp f g)) (h : R.Perms) (su : SelWord R) (eu : su.letters = u)
    (ew : (outSel couponOut (Expr.comp f g) ℓ (SelWord.move h su)).letters = w) (c : Fin M.blocks)
    (bank : InLines T.rep (W.fullRowOf hsize (Expr.comp f g) ℓ h su _ eu ew c))
    (x : T.Entry) (y : Fin M.blocks → T.Entry)
    (hx : ∀ (em : (outSel couponOut f ℓ.2.1 (SelWord.move h su)).letters = v),
      T.Represents x (W.fullRowOf hsize f ℓ.2.1 h su _ eu em c))
    (hy : ∀ (em : (outSel couponOut f ℓ.2.1 (SelWord.move h su)).letters = v) c',
      T.Represents (y c') (W.fullRowOf hsize g ℓ.2.2 1 (outSel couponOut f ℓ.2.1 (SelWord.move h su))
        (outSel couponOut (Expr.comp f g) ℓ (SelWord.move h su)) em ew c')) :
    T.Represents (T.compE x y) (W.fullRowOf hsize (Expr.comp f g) ℓ h su _ eu ew c) := by
  have hm : (SelWord.move h su).letters = u := by rw [SelWord.letters_move, eu]
  have em : (outSel couponOut f ℓ.2.1 (SelWord.move h su)).letters = v :=
    letters_outSel couponLetters f ℓ.2.1 _ hm
  have lv := (LineExpr.letters hl.1).2
  have lw := (LineExpr.letters hl.2).2
  have key := W.fullRowOf_comp hsize f g ℓ hc hsf hsg h su eu em ew
    (lines_of_letters em lv) (lines_of_letters ew lw) c
  rw [key] at bank ⊢
  exact T.compE_spec (hx em) (hy em) bank

/-- **The tensor step represents the full row of a tensor product.** -/
theorem tensE_rep (W : WordLines M) (T : EvenTables M hsize Λ val)
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {u v u' v' : List (Fin R.letters)} (f : Expr R.signature u v) (g : Expr R.signature u' v')
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)) (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ)
    (hsf : KeepsSel laws couponOut f) (hsg : KeepsSel laws couponOut g)
    (hl : LineExpr M (Expr.tensor f g)) (h : R.Perms) (su : SelWord R) (eu : su.letters = u ++ u')
    (ev : (outSel couponOut (Expr.tensor f g) ℓ (SelWord.move h su)).letters = v ++ v') (c : Fin M.blocks)
    (bank : InLines T.rep (W.fullRowOf hsize (Expr.tensor f g) ℓ h su _ eu ev c))
    (x : Fin M.blocks → T.Entry) (y : T.Entry)
    (hx : ∀ (e₁ : SelWord.letters (su.take u.length) = u)
      (f₁ : (outSel couponOut f ℓ.2.1 (SelWord.move (R.topLabel g ℓ.2.2 * h) (su.take u.length))).letters = v) c₁,
      T.Represents (x c₁) (W.fullRowOf hsize f ℓ.2.1 (R.topLabel g ℓ.2.2 * h) (su.take u.length) _ e₁ f₁ c₁))
    (hy : ∀ (e₂ : SelWord.letters (su.drop u.length) = u')
      (f₂ : (outSel couponOut g ℓ.2.2 (SelWord.move h (su.drop u.length))).letters = v'),
      T.Represents y (W.fullRowOf hsize g ℓ.2.2 h (su.drop u.length) _ e₂ f₂ c)) :
    T.Represents (T.tensE x y) (W.fullRowOf hsize (Expr.tensor f g) ℓ h su _ eu ev c) := by
  have e₁ : SelWord.letters (su.take u.length) = u := by
    rw [SelWord.letters_take, eu, List.take_left' rfl]
  have e₂ : SelWord.letters (su.drop u.length) = u' := by
    rw [SelWord.letters_drop, eu, List.drop_left' rfl]
  have hm₁ : (SelWord.move (R.topLabel g ℓ.2.2 * h) (su.take u.length)).letters = u := by
    rw [SelWord.letters_move, e₁]
  have hm₂ : (SelWord.move h (su.drop u.length)).letters = u' := by rw [SelWord.letters_move, e₂]
  have f₁ := letters_outSel couponLetters f ℓ.2.1 _ hm₁
  have f₂ := letters_outSel couponLetters g ℓ.2.2 _ hm₂
  have lu := (LineExpr.letters hl.1).1
  have lv := (LineExpr.letters hl.1).2
  have lv' := (LineExpr.letters hl.2).2
  have key := W.fullRowOf_tensor hsize f g ℓ hc hsf hsg h su eu e₁ e₂ f₁ f₂ ev
    (lines_of_letters e₁ lu) (lines_of_letters f₁ lv) (lines_of_letters f₂ lv') c
  rw [key] at bank ⊢
  exact T.tensE_spec (hx e₁ f₁) (hy e₂ f₂) bank

end SymPlGH.Evaluation.Odd.Record
