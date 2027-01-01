module

public import SymPlGH.Evaluation.Odd.Record.LoopTransportWords

/-!
# The loops of a closed diagram whose root list is not the identity (Lemma 14.49 with (NR3))

A closed labelled diagram whose list at the root is not the identity vanishes (Lemma 14.45 (NR3)), and so does every
diagram enclosing it in the loops of a nonempty word: the nested loops of selected letters read zero at every outer
block (`twReadAt_loopS_eq_zero`), as do those of unselected letters (`twReadAt_loopU_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.LoopCaps

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}
  (M : MoritaLines R laws)

/-- **The nested selected loops of a nonempty word vanish on another list at the root of `D`.** -/
theorem twReadAt_loopS_eq_zero (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (W : List (Fin n))
    (hW : W ≠ []) (ρ : H) (pos : (i : Fin (T.word W (leftLift T.σ W ρ)).length) →
      Fin (R.readerCount ((T.word W (leftLift T.σ W ρ)).get i)))
    (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D) (htop : Expr.top D ℓ ≠ 1) (c' : Fin M.blocks) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopS W D)
      (K.loopLS hreaders W (leftLift T.σ W ρ) pos ℓ) = 0 := by
  obtain ⟨a, W, rfl⟩ := List.exists_cons_of_ne_nil hW
  have hl' : leftLift T.σ W ρ = T.σ a * leftLift T.σ (a :: W) ρ := (T.σ_mul_leftLift_cons a W ρ).symm
  change twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopS W (K.loop1S a D))
      (K.loopLS hreaders W (T.σ a * leftLift T.σ (a :: W) ρ) (T.posTail pos)
        (K.loop1LS a (Fin.cast (hreaders (leftLift T.σ (a :: W) ρ) a) (T.posHead pos)) ℓ)) = 0
  rw [K.twReadAt_loopS M hA hT W ρ (T.σ a * leftLift T.σ (a :: W) ρ) hl' (T.posTail pos) (K.loop1S a D) _ rfl c']
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [K.twReadAt_loop1S M hA hT, ite_eq_right htop, mul_zero]

end SymPlGH.Evaluation.Odd.Record.LoopCaps
