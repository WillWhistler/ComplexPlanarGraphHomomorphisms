module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentCoupon
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReindex

/-!
# The value of a tree of natural coupons is the completion of its value

Lemma 13.25 (the completion `f̂ = c_V^{-1}(f ⊗ I)c_Y` of a map and the tensor rule of the reference tree),
Section 14 (such a map needs no nontrivial list; the tensor rule at two lifts).

At the labels with the list `1` at every node, the value at the unit of an expression whose coupons are natural at
every right lift is the completion of its plain value between the passages of its words at their left lifts
(`LiftedLetters.unitL_eq_conjugate`): a natural coupon reads its completion on the line of the list `1`, composites
compose completions, and the tensor rule at two lifts is the completion of the tensor product
(`completion_tensorAt`). With `unitL_natural` this gives the naturality of the nested genuine cups of a word for the
passage of the word they create (`LiftedLetters.conjugate_cupW`): passing the reference through the cups leaves it
beside them.

* `LiftedLetters.wordPassageAt_append_reindex`: the passage of a concatenation is the cable of the passages of its
  parts;
* `LiftedLetters.unitL_eq_conjugate`: **the value of a tree of natural coupons is the completion of its value**;
* `LiftedLetters.conjugate_cupW`: **the nested genuine cups are natural for the passage of the word they create**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The passage of a concatenated word at a lift is the cable of the passages of its parts**, reindexed. -/
theorem wordPassageAt_append_reindex (laws : R.Laws) (u u' : List (Fin n)) (l : H) :
    wordPassageAt T.σ (T.passage laws) (u ++ u') l =
      ((wordPassageAt T.σ (T.passage laws) u l).cable
        (wordPassageAt T.σ (T.passage laws) u' (wordPerm T.σ u * l))).reindex (appendEquiv T.dim u u') :=
  RefPassage.ext_of (wordPassageAt_append_c T.σ (T.passage laws) u u' l _ rfl)
    (wordPassageAt_append_cinv T.σ (T.passage laws) u u' l _ rfl)

/-- **The value of a tree of natural coupons is the completion of its value** (Lemma 13.25 and Section 14): at the
labels with the list `1` at every node, the value at the unit of an expression without readers whose coupons are
natural at every right lift is the completion of its plain value between the passages of its words
at their left lifts. -/
theorem unitL_eq_conjugate (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) :
    ∀ {u v : List (Fin n)} (e : Expr S u v),
      SymPlGH.Record.Direct.ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) e →
      ∀ (ρ : H) (ℓ : Expr.Labels R.Perms readers e), Expr.IsOnes e ℓ →
        T.unitL laws mat A readers hreaders ρ e ℓ =
          conjugate (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u ρ))
            (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v ρ)) (Expr.value T.dim mat e)
  | _, _, .coupon k, hF, ρ, g, hg => by
      have hN : R.TwistedBy laws (R.slotAction 1 * A (nodeTwist T.σ (S.input k) (S.output k) ρ))
          (conjugate (wordPassageAt T.σ (T.passage laws) (S.input k) (leftLift T.σ (S.input k) ρ))
            (wordPassageAt T.σ (T.passage laws) (S.output k) (leftLift T.σ (S.output k) ρ)) (mat k)) := by
        rw [laws.slotAction_one, Matrix.one_mul]
        exact hF ρ
      have hg' : (1 : R.Perms) = g := hg.symm
      rw [T.unitL_coupon ρ k g, RecordDatum.twPart_of_twistedBy laws (hA.mul_adj _) hN, ite_eq_left hg']
      rfl
  | _, _, .id w, _, ρ, g, hg => by
      have hg' : (1 : R.Perms) = g := hg.symm
      rw [T.unitL_id_ite hA ρ w g, ite_eq_left hg']
      exact (conjugate_one _).symm
  | _, _, .read _, hF, _, _, _ => hF.elim
  | _, _, .comp (v := v) (w := w) f g, hF, ρ, ℓ, hℓ => by
      obtain ⟨k₀, ℓf, ℓg⟩ := ℓ
      obtain ⟨hk, hf, hg⟩ := hℓ
      have hk' : Expr.top g ℓg * act (nodeTwist T.σ v w ρ) (Expr.top f ℓf) = k₀ := by
        rw [Expr.top_of_isOnes f ℓf hf, Expr.top_of_isOnes g ℓg hg, RecordDatum.act_one_right laws hA, one_mul]
        exact hk.symm
      rw [T.unitL_comp_ite hA ρ f g k₀ ℓf ℓg, ite_eq_left hk', unitL_eq_conjugate hA hT f hF.1 ρ ℓf hf,
        unitL_eq_conjugate hA hT g hF.2 ρ ℓg hg, ← conjugate_mul]
      rfl
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, hF, ρ, ℓ, hℓ => by
      obtain ⟨k₀, ℓf, ℓg⟩ := ℓ
      obtain ⟨hk, hf, hg⟩ := hℓ
      have hk' : Expr.top f ℓf * act (nodeTwist T.σ u v (leftLift T.σ v' ρ)) (Expr.top g ℓg) = k₀ := by
        rw [Expr.top_of_isOnes f ℓf hf, Expr.top_of_isOnes g ℓg hg, RecordDatum.act_one_right laws hA, one_mul]
        exact hk.symm
      rw [T.unitL_tensor_ite hA hT ρ f g k₀ ℓf ℓg, ite_eq_left hk', tensorConjAt_eq_val]
      have hfv : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
          (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) (leftLift T.σ v' ρ) f ℓf) =
            T.unitL laws mat A readers hreaders (leftLift T.σ v' ρ) f ℓf := rfl
      have hgv : atUnit (R.regAlgebra laws) (Expr.liftTerm (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat
          (fun t g => R.conjResolution (A t) g) readers (T.liftedReader readers hreaders) ρ g ℓg) =
            T.unitL laws mat A readers hreaders ρ g ℓg := rfl
      rw [hfv, hgv, unitL_eq_conjugate hA hT f hF.1 _ ℓf hf, unitL_eq_conjugate hA hT g hF.2 ρ ℓg hg]
      -- the tensor rule of two completions is the completion of the tensor product
      have key := congrArg (atUnit (R.regAlgebra laws)) (completion_tensorAt (R.regAlgebra laws)
        (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ))
        (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ u (leftLift T.σ v' ρ)))
        (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
        (wordPassageAt T.σ (T.passage laws) u' (leftLift T.σ u' ρ))
        (wordPassageAt T.σ (T.passage laws) v' (leftLift T.σ v' ρ)) (Expr.value T.dim mat f) (Expr.value T.dim mat g))
      simp only [completion_eq_leftExtend, atUnit_leftExtend, tensorNodeAt, tensorConjAt_eq_val] at key
      rw [← key]
      -- the cables of the passages of the parts are the passages of the concatenations
      have hin : wordPassageAt T.σ (T.passage laws) (u ++ u') (leftLift T.σ (u ++ u') ρ) =
          ((wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ)).cable
            (wordPassageAt T.σ (T.passage laws) u' (leftLift T.σ u' ρ))).reindex (appendEquiv T.dim u u') := by
        rw [T.wordPassageAt_append_reindex laws u u', wordPerm_mul_leftLift_append]
      have hout : wordPassageAt T.σ (T.passage laws) (v ++ v') (leftLift T.σ (v ++ v') ρ) =
          ((wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ))).cable
            (wordPassageAt T.σ (T.passage laws) v' (leftLift T.σ v' ρ))).reindex (appendEquiv T.dim v v') := by
        rw [T.wordPassageAt_append_reindex laws v v', wordPerm_mul_leftLift_append, leftLift_append]
      rw [hin, hout, show Expr.value T.dim mat (Expr.tensor f g) =
        (Expr.value T.dim mat f ⊗ₖ Expr.value T.dim mat g).submatrix (appendEquiv T.dim v v')
          (appendEquiv T.dim u u') from rfl, conjugate_reindex]
      rfl

open Classical in
/-- **The nested genuine cups are natural for the passage of the word they create** (Section 14: the
restricted genuine cap is nonzero there by the snake): with cups natural and untwisted at every lift, the completion of
the value of the nested cups of a word through the passage of the created word is the value beside the reference. -/
theorem conjugate_cupW (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (dual : Fin n → Fin n)
    (cupL : ∀ a, Expr S [] [dual a, a])
    (hcupF : ∀ a, SymPlGH.Record.Direct.ForcedBy
      (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k) (cupL a))
    (hcupU : ∀ a, Expr.Untwisted T.σ (cupL a)) (w : List (Fin n)) (ρ : H) :
    conjugate (RefPassage.trivial R.Reg L.K)
        (wordPassageAt T.σ (T.passage laws) (dualRev dual w ++ w) (leftLift T.σ (dualRev dual w ++ w) ρ))
        (Expr.value T.dim mat (Bend.cupW dual cupL w)) =
      (1 : Matrix R.Reg R.Reg L.K) ⊗ₖ Expr.value T.dim mat (Bend.cupW dual cupL w) := by
  obtain ⟨ν, hν⟩ := Expr.exists_isOnes (G := R.Perms) (readers := readers) (Bend.cupW dual cupL w)
    (Expr.forcedBy_cupW dual cupL hcupF w)
  have h1 := T.unitL_eq_conjugate (hreaders := hreaders) hA hT (Bend.cupW dual cupL w)
    (Expr.forcedBy_cupW dual cupL hcupF w) ρ ν hν
  have h2 := T.unitL_natural (hreaders := hreaders) hA hT (Bend.cupW dual cupL w)
    (Expr.forcedBy_cupW dual cupL hcupF w) (Expr.untwisted_cupW T.σ dual cupL hcupU w) ρ ν
  rw [ite_eq_left hν] at h2
  rw [← h2, h1]
  rfl

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
