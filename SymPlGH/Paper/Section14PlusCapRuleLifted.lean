module

public import SymPlGH.Paper.Section14PlusCapLifted
public import SymPlGH.Paper.Section14DiscRules

/-! Contraction of the colour cap on lifted labels. -/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Odd.Record.LiftedLetters

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) (laws : R.Laws)
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

variable {a b : Fin n} {u v p : List (Fin n)} (w : List (Fin n))
    (X : Expr S [a, b] []) (g : Expr S u v) (J : Expr S p ((a :: b :: w) ++ u))

theorem typedVal_capLocal (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    (μ : Expr.Labels R.Perms readers (capLocalBefore w X g J))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (capLocalBefore w X g J) μ) (lin : H) (k : R.Perms) (s : H) :
    T.typedVal laws mat A readers hreaders lin ρ (capLocalBefore w X g J) μ k s =
      T.typedVal laws mat A readers hreaders lin ρ (capLocalAfter w X g J)
        (T.capLocalAfterLab w X g J act ρ μ) k s := by
  unfold typedVal
  rw [T.unitL_capLocal laws w X g J hA hT ρ μ hc]

end SymPlGH.Evaluation.Odd.Record.LiftedLetters

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum LiftedLetters
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker TensorProduct

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {act : H → R.Perms → R.Perms}
  {a b : Fin n} {u v p : List (Fin n)} (w : List (Fin n))
  (X : Expr S [a, b] []) (J : Expr S p ((a :: b :: w) ++ u))

theorem stationRow_capLocal (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    (g : Expr S u v) (μ : Expr.Labels R.Perms readers (capLocalBefore w X g J))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (capLocalBefore w X g J) μ)
    (tw : TSel readers) (hw : tw.letters = w ++ v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (capLocalBefore w X g J) μ tw hw c =
      stationRow ML T mat A readers hreaders ρ (capLocalAfter w X g J)
        (T.capLocalAfterLab w X g J act ρ μ) tw hw c := by
  unfold stationRow
  rw [T.typedVal_capLocal laws w X g J hA hT ρ μ hc]

/-- The residual arrangement with the capped leg. -/
abbrev capFront (F : C1Front S u v) :=
  C1Front.tensor (.leg (capLocalLeg w X)) F

/-- These local labels are independent of the fillings of all retained holes. -/
def capFrontLab (act : H → R.Perms → R.Perms) (ρ : H) (F : C1Front S u v)
    (lab : F.Local readers R.Perms) (tw : {tw : TSel readers // tw.letters = w})
    (x : Expr.Labels R.Perms readers X) : (capFront w X F).Local readers R.Perms :=
  (Expr.top X x * act (nodeTwist T.σ (a :: b :: w) w (leftLift T.σ v ρ)) (F.topList lab),
    (sandLab [] w X x, tw), lab)

theorem capFront_labels (ρ : H) (F : C1Front S u v)
    (lab : F.Local readers R.Perms) (tw : {tw : TSel readers // tw.letters = w})
    (ξ : Expr.Labels R.Perms readers X)
    (x : F.Filling readers R.Perms) (ht : F.FillTops lab x) :
    T.capLocalLabels w X (F.expr x) act ρ ξ (F.labels lab x) =
      (capFront w X F).labels (capFrontLab T w X act ρ F lab tw ξ) ((), x) := by
  unfold capLocalLabels
  rw [F.top_labels lab x ht]
  rfl

set_option maxHeartbeats 800000 in
/-- Rule (C1) directly on the original labelled cap. All fillings of the
residual body use a single map and each of their original disc values. -/
theorem rule1_capLocal (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (ρ : H) (c : Fin M.blocks) (μJ : Expr.Labels R.Perms readers J)
    (F : C1Front S u v) (lab : F.Local readers R.Perms)
    (tw : {tw : TSel readers // tw.letters = w}) (ξ : Expr.Labels R.Perms readers X)
    (x : F.Filling readers R.Perms) (μ : Expr.Labels R.Perms readers (capLocalBefore w X (F.expr x) J))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (capLocalBefore w X (F.expr x) J) μ)
    (hJ : μ.2.1.2.1 = μJ) (hX : μ.2.2.2.2.2.1 = ξ) (hF : μ.2.1.2.2.2.2 = F.labels lab x)
    (ht : F.FillTops lab x)
    (hl : ∀ y ∈ T.selWord readers hreaders (tw.val ++ F.tsel lab) (leftLift T.σ (w ++ v) ρ), M.isLine y.1) :
    let lab' := capFrontLab T w X act ρ F lab tw ξ
    stationRow ML T mat A readers hreaders ρ (capLocalBefore w X (F.expr x) J) μ
        ((capFront w X F).tsel lab') ((capFront w X F).tsel_letters lab') c =
      rule1Map ML T mat A readers hreaders act ρ c J μJ (capFront w X F) lab'
        (c1Vals ML T mat A readers hreaders ρ c (capFront w X F) lab' ((),x)) := by
  intro lab'
  have hμ : T.capLocalAfterLab w X (F.expr x) J act ρ μ =
      (μ.1, μJ, (capFront w X F).labels lab' ((), x)) := by
    unfold capLocalAfterLab
    rw [hJ, hX, hF, capFront_labels (act := act) T w X ρ F lab tw ξ x ht]
    rfl
  have hc' := T.capLocalAfterLab_consistent laws w X (F.expr x) J hA ρ μ hc
  rw [hμ] at hc'
  rw [stationRow_capLocal T w X J hA hT ρ _ μ hc, hμ]
  exact rule1 hA hT ρ c J μJ (capFront w X F) lab' ((),x) μ.1 hc' ⟨trivial,ht⟩ hl

end SymPlGH.Paper.StepsDiscs
