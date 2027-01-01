module

public import SymPlGH.Paper.Section14PlusCapLabels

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

/-- The original expression of the capped disc. -/
abbrev capLocalBefore : Expr S p (w ++ v) :=
  Expr.comp (Expr.comp J (Expr.tensor (Expr.id (a :: b :: w)) g)) (capLocalEnd w X v)

/-- The C1 expression with a cap on the left leg and the same right-hand body. -/
abbrev capLocalAfter : Expr S p (w ++ v) :=
  Expr.comp J (Expr.tensor (capLocalLeg w X) g)

/-- The label at the outer node, the labels of the local tensor and the labels of
the remaining body are literally unchanged. -/
def capLocalAfterLab (act : H → R.Perms → R.Perms) (ρ : H)
    (μ : Expr.Labels R.Perms readers (capLocalBefore w X g J)) :
    Expr.Labels R.Perms readers (capLocalAfter w X g J) :=
  (μ.1, μ.2.1.2.1, T.capLocalLabels w X g act ρ μ.2.2.2.2.2.1 μ.2.1.2.2.2.2)

theorem capLocalAfterLab_top (ρ : H) (μ : Expr.Labels R.Perms readers (capLocalBefore w X g J)) :
    Expr.top (capLocalAfter w X g J) (T.capLocalAfterLab w X g J act ρ μ) =
      Expr.top (capLocalBefore w X g J) μ := rfl

set_option maxHeartbeats 800000 in
/-- The new labelled expression is consistent at the same lift. -/
theorem capLocalAfterLab_consistent (hA : TwistLaws R A act) (ρ : H)
    (μ : Expr.Labels R.Perms readers (capLocalBefore w X g J))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (capLocalBefore w X g J) μ) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (capLocalAfter w X g J) (T.capLocalAfterLab w X g J act ρ μ) := by
  refine ⟨hc.1.1, T.capLocalLabels_consistent laws w X g hA ρ _ _ hc.2.1.2.1.1 hc.1.2.1.2.1, ?_⟩
  have htop : Expr.top (Expr.tensor (Expr.id (a :: b :: w)) g) μ.2.1.2.2 =
      Expr.top g μ.2.1.2.2.2.2 := by
    refine hc.1.2.1.2.2.trans ?_
    change μ.2.1.2.2.2.1 * act (nodeTwist T.σ (a :: b :: w) (a :: b :: w) (leftLift T.σ v ρ)) _ = _
    rw [hc.1.2.1.1, nodeTwist_self, RecordDatum.one_act laws hA, one_mul]
  have hout := T.top_sandwich laws hA ρ [] (w ++ v) X μ.2.2 hc.2.1
  have hin : Expr.top (Expr.comp J (Expr.tensor (Expr.id (a :: b :: w)) g)) μ.2.1 =
      Expr.top g μ.2.1.2.2.2.2 *
        act (nodeTwist T.σ ((a :: b :: w) ++ u) ((a :: b :: w) ++ v) ρ)
          (Expr.top J μ.2.1.2.1) := by
    refine hc.1.2.2.trans ?_
    rw [htop]
  refine hc.2.2.trans ?_
  change Expr.top (capLocalEnd w X v) μ.2.2 *
      act (nodeTwist T.σ ((a :: b :: w) ++ v) (w ++ v) ρ)
        (Expr.top (Expr.comp J (Expr.tensor (Expr.id (a :: b :: w)) g)) μ.2.1) =
    (Expr.top X μ.2.2.2.2.2.1 * act (nodeTwist T.σ (a :: b :: w) w (leftLift T.σ v ρ))
      (Expr.top g μ.2.1.2.2.2.2)) *
      act (nodeTwist T.σ ((a :: b :: w) ++ u) (w ++ v) ρ) (Expr.top J μ.2.1.2.1)
  rw [hin, RecordDatum.act_mul laws hA, ← mul_assoc, RecordDatum.act_act laws hA, ← nodeTwist_comp,
    T.nodeTwist_append_right]
  exact congrArg (fun x => (x * _) * _) hout

set_option maxHeartbeats 800000 in
/-- The capped readout is equal to its C1 form at the unit, at the given labels. -/
theorem unitL_capLocal (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    (μ : Expr.Labels R.Perms readers (capLocalBefore w X g J))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (capLocalBefore w X g J) μ) :
    T.unitL laws mat A readers hreaders ρ (capLocalBefore w X g J) μ =
      T.unitL laws mat A readers hreaders ρ (capLocalAfter w X g J) (T.capLocalAfterLab w X g J act ρ μ) := by
  have h' := T.capLocalAfterLab_consistent laws w X g J hA ρ μ hc
  unfold capLocalBefore capLocalAfter
  rw [T.unitL_comp hA ρ _ _ μ hc, T.unitL_comp hA ρ _ _ μ.2.1 hc.1, ← Matrix.mul_assoc,
    T.unitL_capLocal_mul laws w X g hA hT ρ _ _ hc.2.1 hc.1.2.1, T.unitL_comp hA ρ _ _ _ h']
  rfl

end SymPlGH.Evaluation.Odd.Record.LiftedLetters
