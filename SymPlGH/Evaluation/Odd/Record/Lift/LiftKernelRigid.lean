module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelTest
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftForced

@[expose] public section

attribute [local simp] Function.swap

/-!
# The rigidity of the closed tests

Lemma 12.7 (the port tests read through the readings of the node), Section 12 (proof of preservation: the supports are
read through labels that commute with the operation), read in the
labelled frame of Section 14.

A labelling of a term with lifts with a nonzero value is consistent (`cons_of_unitL_ne_zero`). The adjoint expression
of a consistent labelling, at its copied labels with every edge reversed, is consistent (`cons_adjE`): the mirror of a
natural coupon is natural (`natural_of_mirror`), and the label conditions of the reversed composites and of the new
tensor products are those of the expression. **A labelling of any expression with a nonzero value at its labels with
the masked edges reversed that agrees with a labelling consistent after the same reversal at every coordinate not
fixed by consistency is that labelling** (`eq_of_unitL_ne_zero_of_agree`). The reversed labels of the kernel test at
consistent readings are consistent (`cons_kernelLabels`), so this holds for the labels of the kernel test at two
consistent readings (`kernelLabels_eq_of_agree`). The leg tuples of the closed tests then combine with an operation as
soon as their codes at the coordinates not fixed by consistency do.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **A labelling with a nonzero value at the unit is consistent** (Lemma 13.27–2, Lemma 13.27). -/
theorem cons_of_unitL_ne_zero (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H) {u v : List (Fin n)}
    (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (h : T.unitL laws mat A readers hreaders ρ e ℓ ≠ 0) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ := by
  by_contra hn
  apply h
  have hz := R.liftTerm_eq_zero_of_not_consistentNode laws T.dim T.σ (T.passage laws) mat A act readers
    (T.liftedReader readers hreaders) hA.one hA.mul hA.mul_adj hA.mul_hom hA.slotAction (T.passLeft_passage laws)
    (fun w b d g => wordPassageAt_twist hT hA w b d g)
    (fun l a i => T.twistedBy_liftedReader laws readers hreaders l a i) ρ e ℓ hn
  change atUnit (R.regAlgebra laws) _ = 0
  rw [hz]
  ext p q
  simp [atUnit]

variable (Mr : LiftMirrors R T.dim S mat)

/-- **The mirror of a natural coupon is natural**: its completion is the adjoint of the completion of the coupon, read
at the inverse twist, and the adjoint of a map twisted by `A_t⁻¹` is twisted by `A_t`. -/
theorem natural_of_mirror (hA : TwistLaws R A act) (ρ : H) (k : Fin S.coupons) (hk : Mr.good k)
    (h : R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ (Mr.mir k hk)) :
    R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k := by
  have key : ∀ (u' v' : List (Fin n)) (X : Matrix (WordIdx T.dim v') (WordIdx T.dim u') L.K),
      u' = S.output k → v' = S.input k → HEq X (R.adj (mat k)) →
      R.TwistedBy laws (A (nodeTwist T.σ u' v' ρ))
        (conjugate (wordPassageAt T.σ (T.passage laws) u' (leftLift T.σ u' ρ))
          (wordPassageAt T.σ (T.passage laws) v' (leftLift T.σ v' ρ)) X) →
      R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k := by
    intro u' v' X hu hv hX hTw
    subst hu hv
    obtain rfl := eq_of_heq hX
    rw [← adj_conjugate_of_unitary laws (T.wordPassageAt_cinv_eq_adj laws _ _) (T.wordPassageAt_cinv_eq_adj laws _ _),
      nodeTwist_swap T.σ (S.input k) (S.output k) ρ] at hTw
    have h2 := hTw.adj laws (hA.mul_hom _) (hA.adj_mul _)
    rw [hA.adj_eq, inv_inv, R.adj_adj laws] at h2
    exact h2
  exact key _ _ (mat (Mr.mir k hk)) (Mr.input_mir k hk) (Mr.output_mir k hk) (Mr.mat_mir k hk) h

/-- A cast coupon labelled by `g` is consistent at a right lift exactly when `g` is the identity whenever the coupon
is natural there. -/
theorem cons_couponCast (ρ : H) (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u)
    (hv : S.output k = v) (g : R.Perms) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.couponCast k hu hv)
        (Expr.couponCastLabel (readers := readers) k hu hv g) ↔
      (R.LiftNatural laws T.dim T.σ (T.passage laws) mat A ρ k → g = 1) := by
  subst hu hv
  rfl

include laws in
/-- **The adjoint expression of a consistent labelling is consistent** at the copied labels with every edge reversed
at its twist (Lemma 13.27): the mirrors of natural coupons are natural, the reversed lists of identities and
reads are `1`, a reversed composite carries the reversed consistent list (`act_reversed_iff`), and the new tensor
products and identities carry their consistent lists. -/
theorem cons_adjE (hA : TwistLaws R A act) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (h : Mr.Good e) (ℓ : Expr.Labels R.Perms readers e),
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ →
      R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Mr.adjE e h)
        (Expr.twInvAt T.σ act ρ (Mr.adjE e h) (fun _ => true) (Mr.adjLM e h ℓ))
  | ρ, _, _, .coupon k, h, g, hc => by
      change R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ
        (Expr.couponCast (Mr.mir k h) (Mr.input_mir k h) (Mr.output_mir k h))
        (Expr.twInvAt T.σ act ρ (Expr.couponCast (Mr.mir k h) (Mr.input_mir k h) (Mr.output_mir k h)) (fun _ => true)
          (Expr.couponCastLabel (Mr.mir k h) (Mr.input_mir k h) (Mr.output_mir k h) g))
      rw [twInvAt_couponCast, cons_couponCast]
      intro hnat
      have hg : g = 1 := hc (natural_of_mirror T Mr hA ρ k h hnat)
      simp only [Expr.twInvIf, ↓reduceIte, hg, inv_one, act_one_right laws hA]
  | ρ, _, _, .id w, _, g, hc => by
      change Expr.twInvIf (act (nodeTwist T.σ w w ρ)) true g = 1
      have hg : g = 1 := hc
      simp only [Expr.twInvIf, ↓reduceIte, hg, inv_one, act_one_right laws hA]
  | ρ, _, _, .read a, _, ℓ, hc => by
      change Expr.twInvIf (act (nodeTwist T.σ [a] [a] ρ)) true ℓ.1 = 1
      have hg : ℓ.1 = 1 := hc
      simp only [Expr.twInvIf, ↓reduceIte, hg, inv_one, act_one_right laws hA]
  | ρ, _, _, .comp (u := u) (v := v) (w := w) f g, h, ℓ, hc => by
      obtain ⟨hf, hg, hk⟩ := hc
      refine ⟨cons_adjE hA ρ g h.2 ℓ.2.2 hg, cons_adjE hA ρ f h.1 ℓ.2.1 hf, ?_⟩
      change Expr.twInvIf (act (nodeTwist T.σ w u ρ)) true ℓ.1 =
        Expr.top (Mr.adjE f h.1) (Expr.twInvAt T.σ act ρ (Mr.adjE f h.1) (fun _ => true) (Mr.adjLM f h.1 ℓ.2.1)) *
          act (nodeTwist T.σ v u ρ)
            (Expr.top (Mr.adjE g h.2) (Expr.twInvAt T.σ act ρ (Mr.adjE g h.2) (fun _ => true) (Mr.adjLM g h.2 ℓ.2.2)))
      rw [T.top_adjE Mr ρ f h.1 ℓ.2.1, T.top_adjE Mr ρ g h.2 ℓ.2.2]
      simp only [Expr.twInvIf, ↓reduceIte]
      have hcomp : nodeTwist T.σ w u ρ = nodeTwist T.σ v u ρ * nodeTwist T.σ w v ρ := nodeTwist_comp T.σ w v u ρ
      have hb : nodeTwist T.σ v w ρ = (nodeTwist T.σ w v ρ)⁻¹ := nodeTwist_swap T.σ w v ρ
      rw [hcomp]
      refine ((act_reversed_iff laws hA _ _ _ _ _).mpr ?_).symm
      rw [← hb]
      exact hk.symm
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, ℓ, hc => by
      obtain ⟨hf, hg, hk⟩ := hc
      have ht1 : nodeTwist T.σ (v ++ v') (u ++ v') ρ = nodeTwist T.σ v u (leftLift T.σ v' ρ) := by
        rw [nodeTwist_tensor, nodeTwist_self, mul_one]
      have ht2 : nodeTwist T.σ (u ++ v') (u ++ u') ρ = nodeTwist T.σ v' u' ρ := by
        rw [nodeTwist_tensor, nodeTwist_self, one_mul]
      have htc : nodeTwist T.σ (v ++ v') (u ++ u') ρ =
          nodeTwist T.σ (u ++ v') (u ++ u') ρ * nodeTwist T.σ (v ++ v') (u ++ v') ρ :=
        nodeTwist_comp T.σ (v ++ v') (u ++ v') (u ++ u') ρ
      refine ⟨⟨cons_adjE hA (leftLift T.σ v' ρ) f h.1 ℓ.2.1 hf, ?_, ?_⟩,
        ⟨?_, cons_adjE hA ρ g h.2 ℓ.2.2 hg, ?_⟩, ?_⟩
      · change Expr.twInvIf (act (nodeTwist T.σ v' v' ρ)) true (1 : R.Perms) = 1
        simp only [Expr.twInvIf, ↓reduceIte, inv_one, act_one_right laws hA]
      · change Expr.twInvIf (act (nodeTwist T.σ (v ++ v') (u ++ v') ρ)) true (Expr.top f ℓ.2.1) =
          Expr.top (Mr.adjE f h.1)
              (Expr.twInvAt T.σ act (leftLift T.σ v' ρ) (Mr.adjE f h.1) (fun _ => true) (Mr.adjLM f h.1 ℓ.2.1)) *
            act (nodeTwist T.σ v u (leftLift T.σ v' ρ))
              (Expr.twInvIf (act (nodeTwist T.σ v' v' ρ)) true (1 : R.Perms))
        rw [T.top_adjE Mr (leftLift T.σ v' ρ) f h.1 ℓ.2.1]
        simp only [Expr.twInvIf, ↓reduceIte, inv_one, act_one_right laws hA, mul_one, ht1]
      · change Expr.twInvIf (act (nodeTwist T.σ u u (leftLift T.σ u' ρ))) true (1 : R.Perms) = 1
        simp only [Expr.twInvIf, ↓reduceIte, inv_one, act_one_right laws hA]
      · change Expr.twInvIf (act (nodeTwist T.σ (u ++ v') (u ++ u') ρ)) true (Expr.top g ℓ.2.2) =
          Expr.twInvIf (act (nodeTwist T.σ u u (leftLift T.σ u' ρ))) true (1 : R.Perms) *
            act (nodeTwist T.σ u u (leftLift T.σ u' ρ))
              (Expr.top (Mr.adjE g h.2) (Expr.twInvAt T.σ act ρ (Mr.adjE g h.2) (fun _ => true) (Mr.adjLM g h.2 ℓ.2.2)))
        rw [T.top_adjE Mr ρ g h.2 ℓ.2.2]
        simp only [Expr.twInvIf, ↓reduceIte, inv_one, act_one_right laws hA, one_mul, nodeTwist_self,
          one_act laws hA, ht2]
      · change Expr.twInvIf (act (nodeTwist T.σ (v ++ v') (u ++ u') ρ)) true ℓ.1 =
          Expr.twInvIf (act (nodeTwist T.σ (u ++ v') (u ++ u') ρ)) true (Expr.top g ℓ.2.2) *
            act (nodeTwist T.σ (u ++ v') (u ++ u') ρ)
              (Expr.twInvIf (act (nodeTwist T.σ (v ++ v') (u ++ v') ρ)) true (Expr.top f ℓ.2.1))
        simp only [Expr.twInvIf, ↓reduceIte]
        rw [htc]
        refine ((act_reversed_iff laws hA _ _ _ _ _).mpr ?_).symm
        rw [ht1, ← nodeTwist_swap T.σ v u (leftLift T.σ v' ρ)]
        exact hk.symm

include laws in
/-- Reversing a label at a twist is injective. -/
theorem twInvIf_injective (hA : TwistLaws R A act) (t : H) (b : Bool) :
    Function.Injective (Expr.twInvIf (act t) b) := by
  intro g g' e
  cases b
  · exact e
  · simp only [Expr.twInvIf, ↓reduceIte] at e
    exact inv_injective (act_injective laws hA t e)

include laws in
/-- **Reversing the masked edges is injective.** -/
theorem twInvAt_injective (hA : TwistLaws R A act) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (m : ℕ → Bool),
      Function.Injective (Expr.twInvAt (readers := readers) T.σ act ρ e m)
  | ρ, _, _, .coupon k, m, g, g', h => twInvIf_injective (laws := laws) hA _ _ h
  | ρ, _, _, .id w, m, g, g', h => twInvIf_injective (laws := laws) hA _ _ h
  | ρ, _, _, .read a, m, ℓ, ℓ', h => by
      simp only [Expr.twInvAt, Prod.mk.injEq] at h
      exact Prod.ext (twInvIf_injective (laws := laws) hA _ _ h.1) h.2
  | ρ, _, _, .comp f g, m, ℓ, ℓ', h => by
      simp only [Expr.twInvAt, Prod.mk.injEq] at h
      exact Prod.ext (twInvIf_injective (laws := laws) hA _ _ h.1)
        (Prod.ext (twInvAt_injective hA ρ f _ h.2.1) (twInvAt_injective hA ρ g _ h.2.2))
  | ρ, _, _, .tensor (v' := v') f g, m, ℓ, ℓ', h => by
      simp only [Expr.twInvAt, Prod.mk.injEq] at h
      exact Prod.ext (twInvIf_injective (laws := laws) hA _ _ h.1)
        (Prod.ext (twInvAt_injective hA (leftLift T.σ v' ρ) f _ h.2.1) (twInvAt_injective hA ρ g _ h.2.2))

omit [Group H] in
/-- Entry `1 + k + i` of `a :: (l₁ ++ l₂)` with `|l₁| = k` is entry `i` of `l₂`. -/
theorem getElem?_cons_append_right' {α : Type} (a : α) (l₁ l₂ : List α) (i k : ℕ) (hk : l₁.length = k) :
    (a :: (l₁ ++ l₂))[1 + k + i]? = l₂[i]? := by
  subst hk
  exact getElem?_cons_append_right a l₁ l₂ i

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **Reversing the masked edges keeps the agreement of codes at a coordinate**: the reversed label at a coordinate
depends only on the label there. -/
theorem encode_twInvAt_congr :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (m : ℕ → Bool) (ℓ ℓ' : Expr.Labels R.Perms readers e) (j : ℕ),
      (Expr.encode code hr e ℓ)[j]? = (Expr.encode code hr e ℓ')[j]? →
      (Expr.encode code hr e (Expr.twInvAt T.σ act ρ e m ℓ))[j]? =
        (Expr.encode code hr e (Expr.twInvAt T.σ act ρ e m ℓ'))[j]?
  | ρ, _, _, .coupon k, m, g, g', j, hj => by
      cases j with
      | zero =>
        simp only [Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at hj ⊢
        rw [code.injective hj]
      | succ j => simp [Expr.encode]
  | ρ, _, _, .id w, m, g, g', j, hj => by
      cases j with
      | zero =>
        simp only [Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at hj ⊢
        rw [code.injective hj]
      | succ j => simp [Expr.encode]
  | ρ, _, _, .read a, m, ℓ, ℓ', j, hj => by
      rcases j with _ | _ | j
      · simp only [Expr.twInvAt, Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at hj ⊢
        rw [code.injective hj]
      · simpa [Expr.twInvAt, Expr.encode] using hj
      · simp [Expr.encode]
  | ρ, _, _, .comp f g, m, ℓ, ℓ', j, hj => by
      simp only [Expr.twInvAt, Expr.encode] at hj ⊢
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj ⊢
        rw [code.injective hj]
      · by_cases hlt : j < Expr.arity f
        · rw [show j + 1 = 1 + j by omega] at hj ⊢
          rw [getElem?_cons_append_left _ _ _ (by rw [Expr.length_encode]; exact hlt),
            getElem?_cons_append_left _ _ _ (by rw [Expr.length_encode]; exact hlt)] at hj ⊢
          exact encode_twInvAt_congr ρ f _ ℓ.2.1 ℓ'.2.1 j hj
        · obtain ⟨i, rfl⟩ : ∃ i, j = Expr.arity f + i := ⟨j - Expr.arity f, by omega⟩
          rw [show Expr.arity f + i + 1 = 1 + Expr.arity f + i by omega] at hj ⊢
          rw [getElem?_cons_append_right' _ _ _ _ _ (Expr.length_encode code hr f _),
            getElem?_cons_append_right' _ _ _ _ _ (Expr.length_encode code hr f _)] at hj ⊢
          exact encode_twInvAt_congr ρ g _ ℓ.2.2 ℓ'.2.2 i hj
  | ρ, _, _, .tensor (v' := v') f g, m, ℓ, ℓ', j, hj => by
      simp only [Expr.twInvAt, Expr.encode] at hj ⊢
      rcases j with _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj ⊢
        rw [code.injective hj]
      · by_cases hlt : j < Expr.arity f
        · rw [show j + 1 = 1 + j by omega] at hj ⊢
          rw [getElem?_cons_append_left _ _ _ (by rw [Expr.length_encode]; exact hlt),
            getElem?_cons_append_left _ _ _ (by rw [Expr.length_encode]; exact hlt)] at hj ⊢
          exact encode_twInvAt_congr (leftLift T.σ v' ρ) f _ ℓ.2.1 ℓ'.2.1 j hj
        · obtain ⟨i, rfl⟩ : ∃ i, j = Expr.arity f + i := ⟨j - Expr.arity f, by omega⟩
          rw [show Expr.arity f + i + 1 = 1 + Expr.arity f + i by omega] at hj ⊢
          rw [getElem?_cons_append_right' _ _ _ _ _ (Expr.length_encode code hr f _),
            getElem?_cons_append_right' _ _ _ _ _ (Expr.length_encode code hr f _)] at hj ⊢
          exact encode_twInvAt_congr ρ g _ ℓ.2.2 ℓ'.2.2 i hj

include laws in
/-- **The reversed labels of the kernel test at consistent readings are consistent**: its composites carry their
consistent lists by construction, the copies of the state are consistent, and so are the reversed mirrors
(`cons_adjE`). -/
theorem cons_kernelLabels (hA : TwistLaws R A act) (ρ : H) {w : List (Fin n)} (P : Expr S [] w) (h : Mr.Good P)
    (μ lam : Expr.Labels R.Perms readers P)
    (hμ : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ P μ)
    (hlam : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ P lam) :
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Mr.kernelE P h)
      (Expr.twInvAt T.σ act ρ (Mr.kernelE P h) (Mr.kernelMask P h) (Mr.kernelLabels T.σ act ρ P h μ lam)) := by
  rw [twInvAt_kernelLabels]
  refine ⟨⟨⟨hμ, cons_adjE T Mr hA ρ P h lam hlam, ?_⟩, hlam, ?_⟩, cons_adjE T Mr hA ρ P h μ hμ, ?_⟩
  · change _ = Expr.top (Mr.adjE P h) (Expr.twInvAt T.σ act ρ (Mr.adjE P h) (fun _ => true) (Mr.adjLM P h lam)) *
      act (nodeTwist T.σ w [] ρ) (Expr.top P μ)
    rw [T.top_adjE Mr ρ P h lam]
    rfl
  · rfl
  · change _ = Expr.top (Mr.adjE P h) (Expr.twInvAt T.σ act ρ (Mr.adjE P h) (fun _ => true) (Mr.adjLM P h μ)) *
      act (nodeTwist T.σ w [] ρ) _
    rw [T.top_adjE Mr ρ P h μ]
    rfl

/-- **The rigidity of the closed tests** (Lemma 13.27: all other selections are forced; Lemma 14.36): a labelling of an
expression whose value at the unit, at its labels with the masked edges reversed, does not vanish and which agrees
with a labelling consistent after the same reversal at every coordinate not fixed by consistency is that labelling. -/
theorem eq_of_unitL_ne_zero_of_agree (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {u v : List (Fin n)} (e : Expr S u v) (m : ℕ → Bool) (ℓ ℓ₀ : Expr.Labels R.Perms readers e)
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e (Expr.twInvAt T.σ act ρ e m ℓ₀))
    (hne : T.unitL laws mat A readers hreaders ρ e (Expr.twInvAt T.σ act ρ e m ℓ) ≠ 0)
    (hag : ∀ j, ¬ T.FreeCoord laws mat A ρ e j → (Expr.encode code hr e ℓ)[j]? = (Expr.encode code hr e ℓ₀)[j]?) :
    ℓ = ℓ₀ := by
  have hc1 := T.cons_of_unitL_ne_zero hA hT ρ e _ hne
  apply twInvAt_injective T (laws := laws) hA ρ e m
  refine T.eq_of_cons_of_agree code hr ρ e (fun j => ¬ T.FreeCoord laws mat A ρ e j)
    (fun j _ => (em (T.FreeCoord laws mat A ρ e j)).symm) _ _ hc1 hc (fun j hj => ?_)
  exact T.encode_twInvAt_congr code hr ρ e _ ℓ _ j (hag j hj)

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
