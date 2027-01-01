module

public import SymPlGH.Evaluation.Odd.Record.LiftedTensorCoherence

/-! The expansion of a composite term uses products of identities for its idle
wires. Collapse those products at their actual lifted labels under any composite
or juxtaposition. -/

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

/-- Replacing idle wires in a labelled expression. Every other label is unchanged. -/
inductive IdleReduction {G : Type} [One G] {r : Fin n → ℕ} {S : CouponSignature n} :
    {u v : List (Fin n)} → (e e' : Expr S u v) →
      Expr.Labels G r e → Expr.Labels G r e' → Prop
  | keep {u v} {e : Expr S u v} {μ : Expr.Labels G r e} : IdleReduction e e μ μ
  | wire {u} {k : G} : IdleReduction (Expr.id (S := S) u) (.id u) k 1
  | join {u v} {f : Expr S u u} {g : Expr S v v} {k : G}
      {x : Expr.Labels G r f} {y : Expr.Labels G r g} :
      IdleReduction f (.id u) x 1 → IdleReduction g (.id v) y 1 →
      IdleReduction (.tensor f g) (.id (u ++ v)) (k,x,y) 1
  | comp {u v w} {f f' : Expr S u v} {g g' : Expr S v w} {k : G}
      {x : Expr.Labels G r f} {y : Expr.Labels G r g} {x' : Expr.Labels G r f'} {y' : Expr.Labels G r g'} :
      IdleReduction f f' x x' → IdleReduction g g' y y' →
      IdleReduction (.comp f g) (.comp f' g') (k,x,y) (k,x',y')
  | tensor {u v a b} {f f' : Expr S u v} {g g' : Expr S a b} {k : G}
      {x : Expr.Labels G r f} {y : Expr.Labels G r g} {x' : Expr.Labels G r f'} {y' : Expr.Labels G r g'} :
      IdleReduction f f' x x' → IdleReduction g g' y y' →
      IdleReduction (.tensor f g) (.tensor f' g') (k,x,y) (k,x',y')

set_option maxHeartbeats 800000 in
/-- Consistency, top label and the entire lifted matrix survive this replacement. -/
theorem idleReduction_sound (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    {u v : List (Fin n)} {e e' : Expr S u v}
    {μ : Expr.Labels R.Perms readers e} {ν : Expr.Labels R.Perms readers e'}
    (h : IdleReduction e e' μ ν) (ρ : H)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e μ) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e' ν ∧
    Expr.top e μ = Expr.top e' ν ∧
    T.unitL laws mat A readers hreaders ρ e μ = T.unitL laws mat A readers hreaders ρ e' ν := by
  induction h generalizing ρ with
  | keep => exact ⟨hc, rfl, rfl⟩
  | @wire u k =>
      have hk : k = 1 := hc
      cases hk
      exact ⟨hc,rfl,rfl⟩
  | @join u v f g k x y _ _ ih₁ ih₂ =>
      obtain ⟨cf, tf, vf⟩ := ih₁ _ hc.1
      obtain ⟨cg, tg, vg⟩ := ih₂ _ hc.2.1
      change Expr.top f x = 1 at tf
      change Expr.top g y = 1 at tg
      have hk : k = Expr.top f x * act (nodeTwist T.σ u u (leftLift T.σ v ρ)) (Expr.top g y) := hc.2.2
      rw [tf, tg, nodeTwist_self, RecordDatum.one_act laws hA, one_mul] at hk
      have hc' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
          (Expr.id (S := S) (u ++ v)) 1 := rfl
      refine ⟨hc', hk, ?_⟩
      refine T.matrix_eq_of_relL laws (u := u) (u' := v) (leftLift T.σ (u ++ v) ρ) _ _ fun p i j => ?_
      rw [T.unitL_tensor_relL laws hA hT ρ f g _ hc, T.unitL_id hA ρ (u ++ v) 1 hc']
      dsimp only
      rw [vf, vg, T.unitL_id hA _ _ _ cf, T.unitL_id hA _ _ _ cg, tg, nodeTwist_self,
        storedList, laws.slotAction_one, hA.one, Matrix.mul_one, Matrix.one_kronecker_one]
      simp only [Matrix.one_mulVec]
  | @comp u v w f f' g g' k x y x' y' _ _ ih₁ ih₂ =>
      obtain ⟨cf, tf, vf⟩ := ih₁ _ hc.1
      obtain ⟨cg, tg, vg⟩ := ih₂ _ hc.2.1
      have hk : k = Expr.top g y * act (nodeTwist T.σ v w ρ) (Expr.top f x) := hc.2.2
      rw [tf,tg] at hk
      have hc' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
          (.comp f' g') (k,x',y') := ⟨cf, cg, hk⟩
      refine ⟨hc', rfl, ?_⟩
      rw [T.unitL_comp hA ρ f g _ hc, T.unitL_comp hA ρ f' g' _ hc']
      exact congrArg₂ (· * ·) vg vf
  | @tensor u v a b f f' g g' k x y x' y' _ _ ih₁ ih₂ =>
      obtain ⟨cf, tf, vf⟩ := ih₁ _ hc.1
      obtain ⟨cg, tg, vg⟩ := ih₂ _ hc.2.1
      have hk : k = Expr.top f x * act (nodeTwist T.σ u v (leftLift T.σ b ρ)) (Expr.top g y) := hc.2.2
      rw [tf,tg] at hk
      have hc' : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
          (.tensor f' g') (k,x',y') := ⟨cf, cg, hk⟩
      refine ⟨hc', rfl, ?_⟩
      refine T.matrix_eq_of_relL laws (u := u) (u' := a) (leftLift T.σ (u ++ a) ρ) _ _ fun p i j => ?_
      rw [T.unitL_tensor_relL laws hA hT ρ f g _ hc, T.unitL_tensor_relL laws hA hT ρ f' g' _ hc']
      dsimp only
      rw [vf, vg, tg]

end SymPlGH.Evaluation.Odd.Record.LiftedLetters
