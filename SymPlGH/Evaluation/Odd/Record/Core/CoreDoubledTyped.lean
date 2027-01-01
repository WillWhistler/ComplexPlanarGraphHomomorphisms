module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreDoubledNode
public import SymPlGH.Evaluation.Odd.Record.Core.CoreProbeSlice
public import SymPlGH.Even.Direct.Route.RouteTypedImage
public import SymPlGH.Evaluation.Odd.Record.TypedLines
public import SymPlGH.Evaluation.Odd.Record.RowsCast
public import SymPlGH.Evaluation.Odd.Record.Core.CoreProbeMatrix

@[expose] public section

attribute [local simp] Function.swap

/-!
# The doubled test of a node at the lifts

Lemma 12.7 (the doubled test `M_λ = t_λ* S_λ t_λ`), Section 14 (a
node at a right lift, twisted or not, has its value at the unit through the passages of its letters at their lifts; an
untwisted expression has the value of its typed image, renumbered by the coordinates of the typed words).

* `LiftedLetters.unitL_doubledRead`: **the doubled read node at the lifts is the doubled test `Y* Y` of the node**,
  `Y` the selection of the output selected word at its left lift after the value of the node, for every node;
* `LiftedLetters.unitL_doubledRead_typedVal`: the same doubled test, read on the typed words at their lifts
  (`typedVal`) and renumbered by the coordinates of the typed input word;
* `LiftedLetters.unitL_doubledRead_typed`: **for an untwisted node it is the doubled test of the datum of its typed
  image at the twist `1`**.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The doubled read node at the lifts is the doubled test of the node** (Lemma 12.7 at the
lifts): at a right lift `ρ`,
every node `e` and every reading, the value at the unit of `(e ; readsOn v) ; (e ; readsOn v)†` is `Y* Y`, `Y` the
selection of `tv` at the left lift of `v` after the value of `e`. -/
theorem unitL_doubledRead (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (Mr : LiftMirrors R T.dim S mat)
    (ρ : H) {u v : List (Fin n)} (eN : Expr S u v) (hN : Mr.Good (readNodeE S eN))
    (ℓ : Expr.Labels R.Perms readers eN) (tv : TSel readers) (htv : tv.letters = v) :
    T.unitL laws mat A readers hreaders ρ (T.doubledE Mr (readNodeE S eN) hN)
        (T.doubledLabels act Mr ρ (readNodeE S eN) hN (readNodeLabels eN ℓ tv htv)) =
      R.adj (T.selAtL laws v (leftLift T.σ v ρ) tv.pos * T.unitL laws mat A readers hreaders ρ eN ℓ) *
        (T.selAtL laws v (leftLift T.σ v ρ) tv.pos * T.unitL laws mat A readers hreaders ρ eN ℓ) := by
  rw [T.unitL_doubledE Mr hA hT ρ _ hN, T.unitL_readNode hA hT ρ eN ℓ tv htv]

/-- **The doubled read node at the lifts is the renumbered doubled test of the value in typed
coordinates** (Lemma 12.7 at
the lifts, every node): the doubled test of the value at the right lift `ρ` at the typed selected word of `tv`,
renumbered by the coordinates of the typed input word. -/
theorem unitL_doubledRead_typedVal (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (Mr : LiftMirrors R T.dim S mat) (ρ : H) {u v : List (Fin n)} (eN : Expr S u v) (hN : Mr.Good (readNodeE S eN))
    (ℓ : Expr.Labels R.Perms readers eN) (tv : TSel readers) (htv : tv.letters = v) :
    T.unitL laws mat A readers hreaders ρ (T.doubledE Mr (readNodeE S eN) hN)
        (T.doubledLabels act Mr ρ (readNodeE S eN) hN (readNodeLabels eN ℓ tv htv)) =
      (R.dTestM laws (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ eN ℓ 1 1)
          (T.selWord readers hreaders tv (leftLift T.σ v ρ))).submatrix
        (renumRow (T.wordEquiv u (leftLift T.σ u ρ)).symm) (renumRow (T.wordEquiv u (leftLift T.σ u ρ)).symm) := by
  have hUe : T.unitL laws mat A readers hreaders ρ eN ℓ =
      (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ eN ℓ 1 1).submatrix
        (renumRow (T.wordEquiv v (leftLift T.σ v ρ)).symm) (renumRow (T.wordEquiv u (leftLift T.σ u ρ)).symm) := by
    rw [T.typedVal_one hA, Matrix.submatrix_submatrix]
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp [renumRow, Prod.map]
  rw [T.unitL_doubledRead hA hT Mr ρ eN hN ℓ tv htv, hUe]
  unfold selAtL RecordDatum.dTestM
  rw [T.posOf_selWord readers hreaders]
  have hmul : (R.selAt laws (T.word v (leftLift T.σ v ρ)) tv.pos).submatrix
        (Prod.map id (T.wordEquiv v (leftLift T.σ v ρ)).symm) (Prod.map id (T.wordEquiv v (leftLift T.σ v ρ)).symm) *
      (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ eN ℓ 1 1).submatrix
        (renumRow (T.wordEquiv v (leftLift T.σ v ρ)).symm) (renumRow (T.wordEquiv u (leftLift T.σ u ρ)).symm) =
      (R.selAt laws (T.word v (leftLift T.σ v ρ)) tv.pos *
        T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ eN ℓ 1 1).submatrix
        (renumRow (T.wordEquiv v (leftLift T.σ v ρ)).symm) (renumRow (T.wordEquiv u (leftLift T.σ u ρ)).symm) :=
    Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv v (leftLift T.σ v ρ)).symm) _
  rw [hmul]
  ext p q
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply]
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv v (leftLift T.σ v ρ)).symm) _ _
    (fun _ => rfl)

/-- **The right column of the doubled read node at the lifts is that of the doubled test of the value in typed
coordinates** (Lemma 12.7 at the lifts, every node): the right action at the input word at its left
lift is the renumbered
right action of the typed input word. -/
theorem unitL_doubledRead_col_typedVal (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (Mr : LiftMirrors R T.dim S mat) (ρ : H) {u v : List (Fin n)} (eN : Expr S u v) (hN : Mr.Good (readNodeE S eN))
    (ℓ : Expr.Labels R.Perms readers eN) (tv : TSel readers) (htv : tv.letters = v) (z : R.Reg → L.K) :
    T.unitL laws mat A readers hreaders ρ (T.doubledE Mr (readNodeE S eN) hN)
        (T.doubledLabels act Mr ρ (readNodeE S eN) hN (readNodeLabels eN ℓ tv htv)) *
        passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ)) z =
      (R.dTestM laws (T.typedVal laws mat A readers hreaders (leftLift T.σ u ρ) ρ eN ℓ 1 1)
          (T.selWord readers hreaders tv (leftLift T.σ v ρ)) *
        passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u (leftLift T.σ u ρ))) z).submatrix
        (renumRow (T.wordEquiv u (leftLift T.σ u ρ)).symm) (renumRow (T.wordEquiv u (leftLift T.σ u ρ)).symm) := by
  have hr : passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ)) z =
      (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u (leftLift T.σ u ρ))) z).submatrix
        (renumRow (T.wordEquiv u (leftLift T.σ u ρ)).symm) (renumRow (T.wordEquiv u (leftLift T.σ u ρ)).symm) := by
    rw [WordLines.passRightAct_wordPassage_view (laws := laws) T u (leftLift T.σ u ρ) z]
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp [renumRow, Equiv.prodCongr_apply, Prod.map]
  rw [T.unitL_doubledRead_typedVal hA hT Mr ρ eN hN ℓ tv htv, hr]
  exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv u (leftLift T.σ u ρ)).symm) _

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
