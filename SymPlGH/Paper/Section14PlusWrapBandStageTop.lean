module

public import SymPlGH.Paper.Section14PlusWrapBandSlotsOf

/-!
# The top labels of the regrouped inner discs of the letters of a band (proof of Lemma 14.36, Rule 2)

The discrete datum of each letter of a band carries the top label of the regrouped inner disc at the letter
(`bandStageData`). When the nested cups of the rests of the band carry the top label `1`, every such top label is the
top label of the wrapped disc at its labels (`bandStageData_top`, from `top_bandNext` at each letter): the data of the
letters need no top label of their own, the top part of the code of the direction of the wrapped disc gives it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S [] [fa x, fb x])

/-- **The top labels of the regrouped inner discs of the letters of a band are the top label of the wrapped disc**,
when the nested cups of the rests of the band carry the top label `1`. -/
theorem bandStageData_top (hA : TwistLaws R A act) {w : List (Fin n)} (Y : Expr S [] w) :
    ∀ (Xs : List ι) (ρ : H) (tRr : TSel readers) (μ : Expr.Labels R.Perms readers (bandX rc Xs Y)),
      BandCupsTop rc Xs μ.2.1.2.2 →
      ∀ p ∈ bandStageData (laws := laws) (mat := mat) (A := A) T act readers rc Y Xs ρ tRr μ,
        p.2.2 = Expr.top Y (bandInner rc Xs Y μ)
  | [], _, _, _, _, p, hp => by simp [bandStageData] at hp
  | [_], _, [], _, _, p, hp => by simp [bandStageData] at hp
  | [x], ρ, _ :: _, μ, _, p, hp => by
      simp only [bandStageData, List.mem_singleton] at hp
      subst hp
      rfl
  | _ :: _ :: _, _, [], _, _, p, hp => by simp [bandStageData] at hp
  | x :: x' :: X, ρ, t :: tRr, μ, htop, p, hp => by
      simp only [bandStageData, List.mem_cons] at hp
      rcases hp with hp | hp
      · subst hp
        exact top_bandNext (laws := laws) (mat := mat) (A := A) (T := T) (act := act) rc hA ρ x x' X Y μ htop.1
      · rw [bandStageData_top hA Y (x' :: X) (leftLift T.σ [t.1] ρ) tRr _ htop.2 p hp]
        exact congrArg (Expr.top Y) (bandInner_bandNext (laws := laws) (mat := mat) (A := A) (T := T) (act := act)
          rc ρ x x' X Y μ)

end SymPlGH.Paper.StepsDiscs
