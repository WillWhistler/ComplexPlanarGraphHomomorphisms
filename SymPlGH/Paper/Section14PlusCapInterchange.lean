module

public import SymPlGH.Evaluation.Odd.Record.LiftedTensorCoherence

/-! The left unit and interchange at the actual lifted labels of the colour cap.
The right arm's top label and twist may be arbitrary. -/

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

/-- A leading empty identity can be dropped without changing the value or the labels
of the other arm. -/
theorem unitL_nil_tensor (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {c e : List (Fin n)} (X : Expr S c e)
    (ℓ : Expr.Labels R.Perms readers (Expr.tensor (Expr.id []) X))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id []) X) ℓ) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id []) X) ℓ =
      T.unitL laws mat A readers hreaders ρ X ℓ.2.2 := by
  refine T.matrix_eq_of_relL laws (u := []) (u' := c) (leftLift T.σ ([] ++ c) ρ) _ _ fun p i j => ?_
  have hx : ∀ (φ : Matrix R.Reg R.Reg L.K) (a : R.Reg),
      ((φ ⊗ₖ (1 : Matrix (WordIdx T.dim []) (WordIdx T.dim []) L.K)) *ᵥ
        (Pi.single (p, i) 1 : R.Reg × WordIdx T.dim [] → L.K)) (a, ()) =
        (φ *ᵥ fun b => (Pi.single (p, i) 1 : R.Reg × WordIdx T.dim [] → L.K) (b, ())) a := by
    intro φ a
    rw [kron_one_right_mulVec]
    rfl
  rw [T.unitL_tensor_relL laws hA hT ρ (Expr.id []) X ℓ hc,
    T.unitL_id hA _ [] ℓ.2.1 hc.1, Matrix.one_mulVec, T.relL_nil_left laws, T.relL_nil_left laws]
  simp only [hx]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    (T.unitL_twistedBy hA ρ X ℓ.2.2) (fun b => (Pi.single (p, i) 1 : R.Reg × WordIdx T.dim [] → L.K) (b, ()))]
  rfl

/-- Interchange for a left contraction after a right arm. Its stored list is applied
once, in the same order on both sides. -/
theorem unitL_left_after_right (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (a : Expr.Labels R.Perms readers (Expr.tensor f (Expr.id v')))
    (b : Expr.Labels R.Perms readers (Expr.tensor (Expr.id u) g))
    (c : Expr.Labels R.Perms readers (Expr.tensor f g))
    (ha : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor f (Expr.id v')) a)
    (hb : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id u) g) b)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f g) c)
    (hf : a.2.1 = c.2.1) (hg : b.2.2 = c.2.2) :
    T.unitL laws mat A readers hreaders ρ (Expr.tensor f (Expr.id v')) a *
      T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id u) g) b =
      T.unitL laws mat A readers hreaders ρ (Expr.tensor f g) c := by
  refine T.matrix_eq_of_relL laws (u := u) (u' := u') (leftLift T.σ (u ++ u') ρ) _ _ fun p i j => ?_
  have h1 : storedList R A (Expr.top (Expr.id (S := S) v') a.2.2) (nodeTwist T.σ v' v' ρ) = 1 := by
    change storedList R A a.2.2 _ = 1
    rw [ha.2.1, nodeTwist_self, storedList, laws.slotAction_one, hA.one, Matrix.mul_one]
  rw [← Matrix.mulVec_mulVec, T.unitL_tensor_relL laws hA hT ρ (Expr.id u) g b hb,
      T.unitL_tensor_relL laws hA hT ρ f (Expr.id v') a ha, T.unitL_tensor_relL laws hA hT ρ f g c hc,
      h1, Matrix.one_kronecker_one, Matrix.one_mulVec,
      T.unitL_id hA _ u b.2.1 hb.1, T.unitL_id hA _ v' a.2.2 ha.2.1,
      Matrix.one_mulVec, Matrix.one_mulVec, hf, hg]

end SymPlGH.Evaluation.Odd.Record.LiftedLetters
