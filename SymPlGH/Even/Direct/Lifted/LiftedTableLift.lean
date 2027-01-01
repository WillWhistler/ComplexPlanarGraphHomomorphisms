module

public import SymPlGH.Even.Direct.Lifted.LiftedTableCoupon
public import SymPlGH.Even.Direct.Route.RouteLiftedNodeInputs

/-!
# The table rule at the lifts from the clause and output of the tables at the lifts

Lemma 14.34, read at the lifts (Lemma 14.24).

The output of a table at the lifts (`liftTabF`) is the output selected word of its entry at every labelling consistent
at the lift whose slots are the turn tuple (`tableFlowL_liftTabF`). The clause of a table at the lifts (`liftTabC`)
depends on the positions only off the summed letters, so it holds at every reading agreeing with a word once it holds
at one (`flowAtL_table_liftTab`): the table rule at a table node then asks the clause at one reading and the
agreement of the output.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TableLift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (B : H → Matrix RT.Reg RT.Reg L.K) (hB1 : B 1 = 1) (act : H → RT.Perms → RT.Perms) (hact : ∀ g, act 1 g = g)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, R₀.readerCount a ≤ d) (hrT : ∀ a, RT.readerCount a ≤ d)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (isStrip : ℕ → Bool)
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carriesT : Fin RT.signature.coupons → Bool)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (hXU : ∀ l us vs e, X.table l us vs = some e → Expr.Untwisted T.σ e)
  (hXF : ∀ l us vs e, X.table l us vs = some e → ∀ ρ h, ForcedR RT laws (LiftedLetters.typedImage I ρ e h))

include hB1 hact hrT hXU hXF in
/-- **The output of the tables at the lifts follows the lifted table rule** (`TableFlowL` at `liftTabF`). -/
theorem tableFlowL_liftTabF :
    T.TableFlowL laws hreaders couponOutL mat B act X ws code hr (T.liftTabF I laws hreaders X ws couponOutL) :=
  fun l s t _ _ hE ρ ℓ τ tu hc hy _ =>
    T.liftTabF_flow I laws hreaders B hB1 act hact code hr hrT hXU hXF l s t hE ρ ℓ τ tu hc hy

variable (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R₀.signature.coupons → Bool) (inProgram outP : CExpr R₀.signature → H)
  (couponLettersT : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOutT k g su).letters = RT.signature.output k)
  (smT : Fin RT.letters → Bool) (couponFlowT : CouponFlowS smT couponOutT) (sm : Fin R₀.letters → Bool)
  (hsm : ∀ l a, smT (T.lo l a) = sm a)
  (hXB : ∀ l us vs e, X.table l us vs = some e → isStrip l = false → Expr.SumBlind sm carries e → ∀ ρ h,
    Expr.SumBlind smT carriesT (LiftedLetters.typedImage I ρ e h))

end TableLift

end SymPlGH.Record.Direct
