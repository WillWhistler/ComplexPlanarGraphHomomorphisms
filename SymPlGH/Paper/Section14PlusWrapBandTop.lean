module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Bands
public import SymPlGH.Paper.Section14Rule2Lemma

/-!
# The top label of the wrap by the rest of a band (proof of Lemma 14.36, Rule 2)

At a letter of a band, the map `Ω` of the letter reads the top label of the wrap by the rest of the band at its
regrouped labels (`bandX_stationRow_step`). That top label is the top label of the wrapped disc, when the top label of
the cups of the rest of the band is `1` (`top_bandNext`): the identities of the band carry the lists `1`, and the twists
act trivially on `1`.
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

omit [Group H] in
theorem top_comp_eq {G : Type} {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels G readers (Expr.comp f g)) : Expr.top (Expr.comp f g) ℓ = ℓ.1 := rfl

omit [Group H] in
theorem top_tensor_eq {G : Type} {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (ℓ : Expr.Labels G readers (Expr.tensor f g)) : Expr.top (Expr.tensor f g) ℓ = ℓ.1 := rfl

omit [Group H] in
theorem top_id_eq {G : Type} (u : List (Fin n)) (ℓ : Expr.Labels G readers (Expr.id (S := S) u)) :
    Expr.top (Expr.id (S := S) u) ℓ = ℓ := rfl

set_option maxHeartbeats 4000000 in
/-- **The top label of the wrap by the rest of a band at its regrouped labels is that of the wrapped disc**, when the
top label of the cups of the rest of the band is `1`. -/
theorem top_bandNext (hA : TwistLaws R A act) (ρ : H) (x x' : ι) (X : List ι) {w : List (Fin n)}
    (Y : Expr S [] w) (μ : Expr.Labels R.Perms readers (bandX rc (x :: x' :: X) Y))
    (hcup : Expr.top (bandCupE rc (x' :: X)) μ.2.1.2.2.2.2.2.2.2.1 = 1) :
    Expr.top (bandX rc (x' :: X) Y) (bandNext (laws := laws) (mat := mat) (A := A) T act rc ρ x x' X Y μ) =
      Expr.top Y (bandInner rc (x :: x' :: X) Y μ) := by
  simp only [bandNext, bandFull, bandFLab, LiftedLetters.sandLab, compLab, tensorLab, bandInner, top_comp_eq,
    top_tensor_eq, top_id_eq, castSourceLab_top, nodeTwist_self, hcup, RecordDatum.act_one_right laws hA,
    RecordDatum.one_act laws hA, top_onesL, mul_one, one_mul]
