module

public import SymPlGH.Paper.Section14PlusCrossDualWordDrop

/-! # Plain typed crossings and the bent law at all lifts -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)
  (conj : L.K →+* L.K)

/-- A crossing is plain and satisfies the bent law at every right lift. -/
def PlainBentAt {u v : List (Fin n)} (e : OExpr S u v) : Prop :=
  ∀ (κ : H) (h : Expr.Untwisted T.σ e),
    Expr.PlainPass R (LiftedLetters.typedImage I κ e h) ∧
    BentShape R.letterDim conj R.signatureMat (LiftedLetters.typedImage I κ e h)

theorem plainBentAt_sigma {u v u' v' : List (Fin n)} {e : OExpr S u v} {e' : OExpr S u' v'}
    (he : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨u', v', e'⟩) (hp : PlainBentAt I conj e) :
    PlainBentAt I conj e' := by
  cases he
  exact hp

theorem plainBentAt_rep {u v : List (Fin n)} {e : OExpr S u v} (hp : PlainBentAt I conj e)
    (κ : H) (h : Expr.Untwisted T.σ e)
    {c c' : Fin R.letters} {Y : List (Fin R.letters)}
    (E : OExpr R.signature ([] ++ (Y ++ [c'])) ([c] ++ Y))
    (hs : (⟨_, _, E⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ e h⟩) :
    Expr.PlainPass R E ∧ BentLawW R.letterDim conj (Expr.value R.letterDim R.signatureMat E) := by
  have hE := transfer_sigma (fun _ _ e => Expr.PlainPass R e ∧ BentShape R.letterDim conj R.signatureMat e)
    hs.symm (hp κ h)
  exact ⟨hE.1, (bentShape_iff R.letterDim conj R.signatureMat E).mp hE.2⟩

end SymPlGH.Paper.Section14Record
