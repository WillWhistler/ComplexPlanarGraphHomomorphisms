module

public import SymPlGH.Paper.Section14PlusCapRuleLifted
public import SymPlGH.Paper.Section14PlusLeafIdent

/-! The lifted rule on the actual product of identities in the expansion. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum LiftedLetters SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {act : H → R.Perms → R.Perms}
  {a b : Fin n} {u v p : List (Fin n)} (w : List (Fin n))
  (X : Expr S [a, b] []) (g : Expr S u v) (J : Expr S p ((a :: b :: w) ++ u))

/-- The identity strings in a flattened capped local disc are separate leaves. -/
abbrev capLeaf : Expr S p (w ++ v) :=
  Expr.comp (Expr.comp J (Expr.tensor (leafIdent S (a :: b :: w)) g))
    (Expr.tensor (u := []) (v := []) (Expr.id []) (Expr.tensor X (leafIdent S (w ++ v))))

def capLeafLab (μ : Expr.Labels R.Perms readers (capLeaf w X g J)) :
    Expr.Labels R.Perms readers (capLocalBefore w X g J) :=
  (μ.1, (μ.2.1.1, μ.2.1.2.1, μ.2.1.2.2.1, 1, μ.2.1.2.2.2.2),
    μ.2.2.1, μ.2.2.2.1, μ.2.2.2.2.1, μ.2.2.2.2.2.1, 1)

theorem capLeaf_reduction (μ : Expr.Labels R.Perms readers (capLeaf w X g J)) :
    IdleReduction (capLeaf w X g J) (capLocalBefore w X g J) μ (capLeafLab w X g J μ) :=
  .comp (.comp .keep (.tensor (leafIdent_reduction S _ _) .keep))
    (.tensor .keep (.tensor .keep (leafIdent_reduction S _ _)))

/-- The arranged body carries the original labelled residual expression on the right. -/
abbrev capLeafBodyLab (act : H → R.Perms → R.Perms) (ρ : H)
    (μ : Expr.Labels R.Perms readers (capLeaf w X g J)) :=
  T.capLocalLabels w X g act ρ μ.2.2.2.2.2.1 μ.2.1.2.2.2.2

theorem stationRow_capLeaf_consistent (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (ρ : H) (μ : Expr.Labels R.Perms readers (capLeaf w X g J))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (capLeaf w X g J) μ)
    (tw : TSel readers) (hw : tw.letters = w ++ v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (capLeaf w X g J) μ tw hw c =
      stationRow ML T mat A readers hreaders ρ (capLocalAfter w X g J)
        (μ.1, μ.2.1.2.1, capLeafBodyLab T w X g J act ρ μ) tw hw c := by
  obtain ⟨hc', -, hV⟩ := T.idleReduction_sound laws (hreaders := hreaders) hA hT
    (capLeaf_reduction w X g J μ) ρ hc
  refine Eq.trans ?_ (stationRow_capLocal T w X J hA hT ρ g _ hc' tw hw c)
  unfold stationRow typedVal
  rw [hV]

variable (laws mat A act) in
/-- Local guard. The only information inspected about the filling `g` is its top list.
Consistency inside that filling is deliberately omitted. -/
def capLeafOK (ρ : H) (μ : Expr.Labels R.Perms readers (capLeaf w X g J)) : Prop :=
  R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ J μ.2.1.2.1 ∧
  R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers (leftLift T.σ v ρ)
    (leafIdent S (a :: b :: w)) μ.2.1.2.2.2.1 ∧
  μ.2.1.2.2.1 = Expr.top (leafIdent S (a :: b :: w)) μ.2.1.2.2.2.1 *
    act (nodeTwist T.σ (a :: b :: w) (a :: b :: w) (leftLift T.σ v ρ)) (Expr.top g μ.2.1.2.2.2.2) ∧
  μ.2.1.1 = μ.2.1.2.2.1 * act (nodeTwist T.σ ((a :: b :: w) ++ u) ((a :: b :: w) ++ v) ρ)
    (Expr.top J μ.2.1.2.1) ∧
  R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
    (Expr.tensor (u := []) (v := []) (Expr.id []) (Expr.tensor X (leafIdent S (w ++ v)))) μ.2.2 ∧
  μ.1 = μ.2.2.1 * act (nodeTwist T.σ ((a :: b :: w) ++ v) (w ++ v) ρ) μ.2.1.1

theorem capLeaf_consistent_iff (ρ : H) (μ : Expr.Labels R.Perms readers (capLeaf w X g J)) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (capLeaf w X g J) μ ↔
    capLeafOK (laws := laws) (mat := mat) (A := A) (act := act) T w X g J ρ μ ∧
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ g μ.2.1.2.2.2.2 := by
  constructor
  · rintro ⟨⟨hJ, ⟨hi,hg,ht⟩,hl⟩,hc,ho⟩
    exact ⟨⟨hJ,hi,ht,hl,hc,ho⟩,hg⟩
  · rintro ⟨⟨hJ,hi,ht,hl,hc,ho⟩,hg⟩
    exact ⟨⟨hJ, ⟨hi,hg,ht⟩,hl⟩,hc,ho⟩

open Classical in
/-- Rewriting the original capped row for arbitrary labels. In the case where
only the filling is inconsistent both rows vanish. -/
theorem stationRow_capLeaf (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (ρ : H) (μ : Expr.Labels R.Perms readers (capLeaf w X g J))
    (tw : TSel readers) (hw : tw.letters = w ++ v) (c : Fin M.blocks) :
    stationRow ML T mat A readers hreaders ρ (capLeaf w X g J) μ tw hw c =
      if capLeafOK (laws := laws) (mat := mat) (A := A) (act := act) T w X g J ρ μ then
        stationRow ML T mat A readers hreaders ρ (capLocalAfter w X g J)
          (μ.1, μ.2.1.2.1, capLeafBodyLab T w X g J act ρ μ) tw hw c
      else 0 := by
  have ht := capLeaf_consistent_iff (laws := laws) (mat := mat) (A := A) (act := act) T w X g J ρ μ
  split
  next hok =>
    by_cases hg : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ g μ.2.1.2.2.2.2
    · exact stationRow_capLeaf_consistent T w X g J hA hT ρ μ (ht.mpr ⟨hok, hg⟩) tw hw c
    · refine Eq.trans (stationRow_eq_zero_of_not_consistent hA hT ρ _ μ tw hw c
        (fun hc => hg (ht.mp hc).2)) ?_
      exact (stationRow_eq_zero_of_not_consistent hA hT ρ (capLocalAfter w X g J)
        (μ.1, μ.2.1.2.1, capLeafBodyLab T w X g J act ρ μ) tw hw c (fun hc => hg hc.2.1.2.1)).symm
  next hbad =>
    exact stationRow_eq_zero_of_not_consistent hA hT ρ _ μ tw hw c (fun hc => hbad (ht.mp hc).1)

end SymPlGH.Paper.Section14Record
