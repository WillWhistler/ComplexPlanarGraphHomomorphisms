module

public import SymPlGH.Paper.Section14PlusCrossDualWord

/-! # The bent law for the colour passing the empty word -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

namespace StepsDiscs

/-- Crossing the empty word leaves one colour identity. -/
theorem bentShape_id_single {n : ℕ} {S : CouponSignature n} (dim : Fin n → ℕ)
    {K : Type} [Field K] (conj : K →+* K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K) (c : Fin n) :
    BentShape dim conj mat (Expr.id (S := S) [c]) := by
  refine (bentShape_iff dim conj mat (Y := []) (c := c) (c₁ := c) _).mpr ?_
  rintro o o₂ ⟨⟩ ⟨⟩
  simp [Expr.value, appendEquiv, Matrix.one_apply]
  simp only [eq_comm]

end StepsDiscs

namespace Section14Record

/-- Typing the identity of one letter preserves plainness and the bent law at every lift. -/
theorem plainBent_typedImage_id_single {L : ExactFieldPresentation} {R : RecordDatum L}
    {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {T : LiftedLetters R n H}
    {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
    (I : T.CouponImage mat) (conj : L.K →+* L.K) (κ : H) (c : Fin n)
    (h : Expr.Untwisted T.σ (Expr.id (S := S) [c])) :
    StepsDiscs.Expr.PlainPass R (LiftedLetters.typedImage I κ (Expr.id (S := S) [c]) h) ∧
    StepsDiscs.BentShape R.letterDim conj R.signatureMat
      (LiftedLetters.typedImage I κ (Expr.id (S := S) [c]) h) :=
  ⟨trivial, StepsDiscs.bentShape_id_single R.letterDim conj R.signatureMat
    (T.lo (leftLift T.σ [c] κ) c)⟩

end Section14Record


end SymPlGH.Paper
