module

public import SymPlGH.Paper.Section14PlusCapInterchange
public import SymPlGH.Evaluation.Odd.Record.LiftedTwistRules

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

variable {a b : Fin n} {u v : List (Fin n)} (w : List (Fin n))
    (X : Expr S [a, b] []) (g : Expr S u v)

/-- The cap is now one leg of a C1 arrangement. Keep the empty identity
so that the innermost labels agree definitionally. -/
abbrev capLocalLeg : Expr S (a :: b :: w) w :=
  Expr.tensor (Expr.id []) (Expr.tensor X (Expr.id w))

/-- The terminal contraction on a body with remaining front `v`. -/
abbrev capLocalEnd (v : List (Fin n)) : Expr S ((a :: b :: w) ++ v) (w ++ v) :=
  capLocalLeg (w ++ v) X

/-- The consistent labels of the new juxtaposition. -/
def capLocalLabels (act : H → R.Perms → R.Perms) (ρ : H)
    (x : Expr.Labels R.Perms readers X) (y : Expr.Labels R.Perms readers g) :
    Expr.Labels R.Perms readers (Expr.tensor (capLocalLeg w X) g) :=
  (Expr.top X x * act (nodeTwist T.σ (a :: b :: w) w (leftLift T.σ v ρ)) (Expr.top g y),
    sandLab [] w X x, y)

theorem capLocalLabels_consistent (hA : TwistLaws R A act) (ρ : H)
    (x : Expr.Labels R.Perms readers X) (y : Expr.Labels R.Perms readers g)
    (hx : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers
      (leftLift T.σ (w ++ v) ρ) X x)
    (hy : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ g y) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (capLocalLeg w X) g) (T.capLocalLabels w X g act ρ x y) := by
  rw [leftLift_append] at hx
  exact ⟨T.sandLab_consistent laws hA _ [] w X x hx, hy, rfl⟩

/-- A terminal cap on the first two letters factors through the cap on the initial leg. -/
theorem unitL_capLocalEnd (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    (v : List (Fin n)) (ℓ : Expr.Labels R.Perms readers (capLocalEnd w X v))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (capLocalEnd w X v) ℓ) :
    T.unitL laws mat A readers hreaders ρ (capLocalEnd w X v) ℓ =
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (capLocalLeg w X) (Expr.id v))
      (sandLab [] v (capLocalLeg w X) (sandLab [] w X ℓ.2.2.2.1)).2.2 := by
  have hx := hc.2.1.1
  rw [leftLift_append] at hx
  have hi := T.sandLab_consistent laws hA _ [] w X ℓ.2.2.2.1 hx
  have hn := T.sandLab_consistent laws hA ρ [] v (capLocalLeg w X) _ hi
  have he := T.heq_unitL_sandwich_assoc (hreaders := hreaders) laws hA hT ρ [] [] w v rfl rfl
    X ℓ hc _ hn rfl
  exact (eq_of_heq he).trans (T.unitL_nil_tensor laws hA hT ρ _ _ hn)

/-- The value at lifted labels before and after absorption, for the entire right arm. -/
theorem unitL_capLocal_mul (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    (ℓ : Expr.Labels R.Perms readers (capLocalEnd w X v))
    (m : Expr.Labels R.Perms readers (Expr.tensor (Expr.id (a :: b :: w)) g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (capLocalEnd w X v) ℓ)
    (hm : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
      (Expr.tensor (Expr.id (a :: b :: w)) g) m) :
    T.unitL laws mat A readers hreaders ρ (capLocalEnd w X v) ℓ *
      T.unitL laws mat A readers hreaders ρ (Expr.tensor (Expr.id (a :: b :: w)) g) m =
    T.unitL laws mat A readers hreaders ρ (Expr.tensor (capLocalLeg w X) g)
      (T.capLocalLabels w X g act ρ ℓ.2.2.2.1 m.2.2) := by
  have h := T.capLocalLabels_consistent laws w X g hA ρ _ _ hc.2.1.1 hm.2.1
  have hn := T.sandLab_consistent laws hA ρ [] v (capLocalLeg w X) _ h.1
  rw [T.unitL_capLocalEnd laws w X hA hT ρ v ℓ hc]
  exact T.unitL_left_after_right laws hA hT ρ _ _ _ _ _ hn.2.1 hm h rfl rfl

end SymPlGH.Evaluation.Odd.Record.LiftedLetters
