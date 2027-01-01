module

public import SymPlGH.Paper.Section14PlusCrossDualWordMiddle
public import SymPlGH.Paper.Section14PlusCrossDualSquare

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
  (laws : R.Laws)


local notation "𝐓" => (fun _ : ℕ => true)

theorem tsqDrop_of_heq {u v u' v' : List (Fin n)} {e : OExpr S u v} {e' : OExpr S u' v'}
    (hu : u = u') (hv : v = v') (h : HEq e e') {p q : ℕ → Option ℕ}
    (hp : TSq I laws p q (dropReads 𝐓 e')) : TSq I laws p q (dropReads 𝐓 e) := by
  subst u' v'
  rw [eq_of_heq h]
  exact hp

theorem tsqDrop_comp {u v w : List (Fin n)} (f : OExpr S u v) (g : OExpr S v w)
    {p q : ℕ → Option ℕ} (hf : TSq I laws p q (dropReads 𝐓 f)) (hg : Expr.CouponFree g) :
    TSq I laws p q (dropReads 𝐓 (SymPlGH.Evaluation.Odd.Record.Expr.comp f g)) := by
  intro κ h
  exact squareProp_comp_idOnly_right laws
    (idOnly_typedImage I κ _ h.2 (idOnly_dropReads_true g hg)) (hf κ h.1)

theorem tsqDrop_left {Y : List (Fin n)} {c c₁ : Fin n} (e : OExpr S (Y ++ [c]) ([c₁] ++ Y))
    (conj : L.K →+* L.K) (hb : PlainBentAt I conj (dropReads 𝐓 e))
    {p q : ℕ → Option ℕ} (hf : TSq I laws p q (dropReads 𝐓 e)) :
    TSq I laws p q (dropReads 𝐓 (crossLeftXW e)) := by
  unfold crossLeftXW
  refine tsqDrop_comp I laws _ _ ?_ (couponFree_castSource _ _ ⟨trivial, trivial⟩)
  have ht : TTop I laws (dropReads 𝐓 e) :=
    fun κ h => topOne_of_plainPass laws _ (hb κ h).1
  exact tsq_congr I laws (by simp [appPos]) (by simp [appPos])
    (tsq_tensor I laws (tsq_id I laws [] (p := fun _ => none) (q := fun _ => none) (by simp)) hf ht)

end SymPlGH.Paper.Section14Record
