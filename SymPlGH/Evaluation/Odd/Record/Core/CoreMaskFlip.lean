module

public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelTest
public import SymPlGH.Evaluation.Odd.Record.LiftedTwistRules

/-!
# Reversing the edges of an adjoint expression whose labels are partly reversed

Lemma 12.7 (the doubled test `M_λ = t_λ* S_λ t_λ` inside a kernel test), Section 14 (reversing an
edge at its twist: the adjoint label `α_(t⁻¹)(g⁻¹)` of a mirror), Theorem 15.20 and Lemma 15.23.

The closed tests carry their labels before the edges of the mirrors are reversed, with a mask of the reversed edges
(`Expr.twInvAt`). When an expression `e` already contains reversed edges (a mask `m`), the adjoint expression `e†` is
labelled by the copies of the labels of `e` (`LiftMirrors.adjLM`): reversing every edge of `e†` at the copies of the
reversed labels is the same as reversing, at the copies of the labels themselves, exactly the edges not reversed in
`e` (`LiftMirrors.adjFlip`). An edge reversed twice is not reversed: the twist of the reversed node is the inverse of
the twist of the node (`nodeTwist_swap`), and `α_(t⁻¹)((α_t(g⁻¹))⁻¹) = g`.

* `Expr.top_twInvAt`: the top list of a reversed labelling is the reversed top list;
* `LiftMirrors.adjFlip`, `LiftMirrors.twInvAt_adjE_adjLM`: the flipped mask of the adjoint expression.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace Expr

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {G : Type} [Group G] {readers : Fin n → ℕ}
  (σ : Fin n → H) (act : H → G → G)

/-- **The top list of a reversed labelling is the reversed top list.** -/
theorem top_twInvAt : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (m : ℕ → Bool) (ℓ : Labels G readers e),
    top e (twInvAt σ act ρ e m ℓ) = twInvIf (act (nodeTwist σ u v ρ)) (m 0) (top e ℓ)
  | _, _, _, .coupon _, _, _ => rfl
  | _, _, _, .id _, _, _ => rfl
  | _, _, _, .read _, _, _ => rfl
  | _, _, _, .comp _ _, _, _ => rfl
  | _, _, _, .tensor _ _, _, _ => rfl

/-- **An edge reversed twice is not reversed** (`α_(t⁻¹)((α_t(g⁻¹))⁻¹) = g`), and once is once. -/
theorem twInvIf_twInvIf (hinv : ∀ t g, act t g⁻¹ = (act t g)⁻¹) (hact : ∀ t t' g, act t (act t' g) = act (t * t') g)
    (hone : ∀ g, act 1 g = g) (t : H) (b : Bool) (g : G) :
    twInvIf (act t⁻¹) true (twInvIf (act t) b g) = twInvIf (act t⁻¹) (!b) g := by
  cases b
  · rfl
  · simp only [twInvIf, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [← hinv, inv_inv, hact, inv_mul_cancel, hone]

/-- The mask of a tensor product splits as that of a composite: the root, the first arm, the second arm. -/
theorem twInvAt_tensor_maskComp (ρ : H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (b : Bool)
    (mf mg : ℕ → Bool) (ℓ : Labels G readers (tensor f g)) :
    twInvAt σ act ρ (tensor f g) (maskComp b mf mg (arity f)) ℓ =
      (twInvIf (act (nodeTwist σ (u ++ u') (v ++ v') ρ)) b ℓ.1, twInvAt σ act (leftLift σ v' ρ) f mf ℓ.2.1,
        twInvAt σ act ρ g mg ℓ.2.2) := by
  have h1 : twInvAt σ act (leftLift σ v' ρ) f (fun j => maskComp b mf mg (arity f) (1 + j)) ℓ.2.1 =
      twInvAt σ act (leftLift σ v' ρ) f mf ℓ.2.1 := by
    refine twInvAt_congr σ act _ f _ _ (fun j hj => ?_) ℓ.2.1
    simp only [maskComp]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 1
    omega
  have h2 : twInvAt σ act ρ g (fun j => maskComp b mf mg (arity f) (1 + arity f + j)) ℓ.2.2 =
      twInvAt σ act ρ g mg ℓ.2.2 := by
    refine twInvAt_congr σ act ρ g _ _ (fun j hj => ?_) ℓ.2.2
    simp only [maskComp]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1
    omega
  change (twInvIf (act (nodeTwist σ (u ++ u') (v ++ v') ρ)) (maskComp b mf mg (arity f) 0) ℓ.1,
    twInvAt σ act (leftLift σ v' ρ) f (fun j => maskComp b mf mg (arity f) (1 + j)) ℓ.2.1,
    twInvAt σ act ρ g (fun j => maskComp b mf mg (arity f) (1 + arity f + j)) ℓ.2.2) = _
  rw [h1, h2]
  rfl

omit [Group H] in
/-- The reversal of a cast coupon is the reversal of its label at the twist of its words. -/
theorem twInvAt_couponCast' [Group H] (ρ : H) (k : Fin S.coupons) {u v : List (Fin n)} (hu : S.input k = u)
    (hv : S.output k = v) (m : ℕ → Bool) (g : G) :
    twInvAt σ act ρ (couponCast k hu hv) m (couponCastLabel (readers := readers) k hu hv g) =
      couponCastLabel k hu hv (twInvIf (act (nodeTwist σ u v ρ)) (m 0) g) := by
  subst hu hv
  rfl

end Expr

namespace LiftMirrors

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {dim : Fin n → ℕ}
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K}
  (M : LiftMirrors R dim S mat)

/-- **The flipped mask of the adjoint expression**: an edge of `e†` is reversed exactly when the corresponding edge
of `e` is not; the identities created by the adjoint of a tensor product are reversed (their lists are `1`). -/
def adjFlip : ∀ {u v : List (Fin n)} (e : Expr S u v), M.Good e → (ℕ → Bool) → ℕ → Bool
  | _, _, .coupon _, _, m => fun _ => !(m 0)
  | _, _, .id _, _, m => fun _ => !(m 0)
  | _, _, .read _, _, m => fun _ => !(m 0)
  | _, _, .comp f g, h, m => Expr.maskComp (!(m 0)) (adjFlip g h.2 fun j => m (1 + Expr.arity f + j))
      (adjFlip f h.1 fun j => m (1 + j)) (Expr.arity (M.adjE g h.2))
  | _, _, .tensor (u := u) (v' := v') f g, h, m => Expr.maskComp (!(m 0))
      (Expr.maskComp (!(m 1)) (adjFlip f h.1 fun j => m (1 + j)) (fun _ => true) (Expr.arity (M.adjE f h.1)))
      (Expr.maskComp (!(m (1 + Expr.arity f))) (fun _ => true) (adjFlip g h.2 fun j => m (1 + Expr.arity f + j))
        (Expr.arity (Expr.id (S := S) u)))
      (Expr.arity (Expr.tensor (M.adjE f h.1) (Expr.id v')))

variable {H : Type} [Group H] {G : Type} [Group G] {readers : Fin n → ℕ} (σ : Fin n → H) (act : H → G → G)

/-- **Reversing every edge of the adjoint expression at the copies of a partly reversed labelling** is reversing the
flipped edges at the copies of the labelling. -/
theorem twInvAt_adjE_adjLM (hinv : ∀ t g, act t g⁻¹ = (act t g)⁻¹)
    (hact : ∀ t t' g, act t (act t' g) = act (t * t') g) (hone : ∀ g, act 1 g = g) :
    ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (h : M.Good e) (m : ℕ → Bool) (ℓ : Expr.Labels G readers e),
      Expr.twInvAt σ act ρ (M.adjE e h) (fun _ => true) (M.adjLM e h (Expr.twInvAt σ act ρ e m ℓ)) =
        Expr.twInvAt σ act ρ (M.adjE e h) (M.adjFlip e h m) (M.adjLM e h ℓ)
  | ρ, _, _, .coupon k, h, m, g => by
      show Expr.twInvAt σ act ρ (Expr.couponCast (M.mir k h) (M.input_mir k h) (M.output_mir k h)) (fun _ => true)
          (Expr.couponCastLabel (readers := readers) (M.mir k h) (M.input_mir k h) (M.output_mir k h)
            (Expr.twInvIf (act (nodeTwist σ (S.input k) (S.output k) ρ)) (m 0) g)) =
        Expr.twInvAt σ act ρ (Expr.couponCast (M.mir k h) (M.input_mir k h) (M.output_mir k h)) (fun _ => !(m 0))
          (Expr.couponCastLabel (readers := readers) (M.mir k h) (M.input_mir k h) (M.output_mir k h) g)
      rw [Expr.twInvAt_couponCast', Expr.twInvAt_couponCast', nodeTwist_swap,
        Expr.twInvIf_twInvIf act hinv hact hone]
  | ρ, _, _, .id w, _, m, g => by
      show Expr.twInvIf (act (nodeTwist σ w w ρ)) true (Expr.twInvIf (act (nodeTwist σ w w ρ)) (m 0) g) =
        Expr.twInvIf (act (nodeTwist σ w w ρ)) (!(m 0)) g
      have e1 := Expr.twInvIf_twInvIf act hinv hact hone (nodeTwist σ w w ρ) (m 0) g
      rw [nodeTwist_self] at e1 ⊢
      rw [inv_one] at e1
      exact e1
  | ρ, _, _, .read a, _, m, ℓ => by
      show (Expr.twInvIf (act (nodeTwist σ [a] [a] ρ)) true
          (Expr.twInvIf (act (nodeTwist σ [a] [a] ρ)) (m 0) ℓ.1), ℓ.2) =
        (Expr.twInvIf (act (nodeTwist σ [a] [a] ρ)) (!(m 0)) ℓ.1, ℓ.2)
      have e1 := Expr.twInvIf_twInvIf act hinv hact hone (nodeTwist σ [a] [a] ρ) (m 0) ℓ.1
      rw [nodeTwist_self, inv_one] at e1
      rw [nodeTwist_self, e1]
  | ρ, _, _, .comp (u := u) (v := v) (w := w) f g, h, m, ℓ => by
      have ef := twInvAt_adjE_adjLM hinv hact hone ρ f h.1 (fun j => m (1 + j)) ℓ.2.1
      have eg := twInvAt_adjE_adjLM hinv hact hone ρ g h.2 (fun j => m (1 + Expr.arity f + j)) ℓ.2.2
      have hall : (fun _ : ℕ => true) =
          Expr.maskComp true (fun _ => true) (fun _ => true) (Expr.arity (M.adjE g h.2)) := by
        funext i
        simp only [Expr.maskComp]
        split_ifs <;> rfl
      show Expr.twInvAt σ act ρ (Expr.comp (M.adjE g h.2) (M.adjE f h.1)) (fun _ => true)
          (Expr.twInvIf (act (nodeTwist σ u w ρ)) (m 0) ℓ.1,
            M.adjLM g h.2 (Expr.twInvAt σ act ρ g (fun j => m (1 + Expr.arity f + j)) ℓ.2.2),
            M.adjLM f h.1 (Expr.twInvAt σ act ρ f (fun j => m (1 + j)) ℓ.2.1)) =
        Expr.twInvAt σ act ρ (Expr.comp (M.adjE g h.2) (M.adjE f h.1))
          (Expr.maskComp (!(m 0)) (M.adjFlip g h.2 fun j => m (1 + Expr.arity f + j))
            (M.adjFlip f h.1 fun j => m (1 + j)) (Expr.arity (M.adjE g h.2)))
          (ℓ.1, M.adjLM g h.2 ℓ.2.2, M.adjLM f h.1 ℓ.2.1)
      rw [hall, Expr.twInvAt_comp_maskComp, Expr.twInvAt_comp_maskComp, ef, eg]
      have e1 := Expr.twInvIf_twInvIf act hinv hact hone (nodeTwist σ u w ρ) (m 0) ℓ.1
      rw [← nodeTwist_swap] at e1
      rw [e1]
  | ρ, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, h, m, ℓ => by
      have ef := twInvAt_adjE_adjLM hinv hact hone (leftLift σ v' ρ) f h.1 (fun j => m (1 + j)) ℓ.2.1
      have eg := twInvAt_adjE_adjLM hinv hact hone ρ g h.2 (fun j => m (1 + Expr.arity f + j)) ℓ.2.2
      have ht1 : nodeTwist σ (v ++ v') (u ++ v') ρ = (nodeTwist σ u v (leftLift σ v' ρ))⁻¹ := by
        rw [nodeTwist_tensor, nodeTwist_self, mul_one, nodeTwist_swap]
      have ht2 : nodeTwist σ (u ++ v') (u ++ u') ρ = (nodeTwist σ u' v' ρ)⁻¹ := by
        rw [nodeTwist_tensor, nodeTwist_self, one_mul, nodeTwist_swap]
      have ht0 : nodeTwist σ (v ++ v') (u ++ u') ρ = (nodeTwist σ (u ++ u') (v ++ v') ρ)⁻¹ := nodeTwist_swap σ _ _ ρ
      have hid : ∀ (w : List (Fin n)) (ρ' : H) (mm : ℕ → Bool),
          Expr.twInvAt σ act ρ' (Expr.id (S := S) w) (readers := readers) mm (1 : G) = (1 : G) := by
        intro w ρ' mm
        show Expr.twInvIf (act (nodeTwist σ w w ρ')) (mm 0) (1 : G) = 1
        cases mm 0
        · rfl
        · simp only [Expr.twInvIf, ↓reduceIte, inv_one, nodeTwist_self, hone]
      show (Expr.twInvIf (act (nodeTwist σ (v ++ v') (u ++ u') ρ)) true
            (Expr.twInvIf (act (nodeTwist σ (u ++ u') (v ++ v') ρ)) (m 0) ℓ.1),
          (Expr.twInvIf (act (nodeTwist σ (v ++ v') (u ++ v') ρ)) true
              (Expr.top f (Expr.twInvAt σ act (leftLift σ v' ρ) f (fun j => m (1 + j)) ℓ.2.1)),
            Expr.twInvAt σ act (leftLift σ v' ρ) (M.adjE f h.1) (fun _ => true)
              (M.adjLM f h.1 (Expr.twInvAt σ act (leftLift σ v' ρ) f (fun j => m (1 + j)) ℓ.2.1)),
            Expr.twInvAt σ act ρ (Expr.id (S := S) v') (readers := readers) (fun _ => true) (1 : G)),
          (Expr.twInvIf (act (nodeTwist σ (u ++ v') (u ++ u') ρ)) true
              (Expr.top g (Expr.twInvAt σ act ρ g (fun j => m (1 + Expr.arity f + j)) ℓ.2.2)),
            Expr.twInvAt σ act (leftLift σ u' ρ) (Expr.id (S := S) u) (readers := readers) (fun _ => true) (1 : G),
            Expr.twInvAt σ act ρ (M.adjE g h.2) (fun _ => true)
              (M.adjLM g h.2 (Expr.twInvAt σ act ρ g (fun j => m (1 + Expr.arity f + j)) ℓ.2.2)))) =
        Expr.twInvAt σ act ρ (Expr.comp (Expr.tensor (M.adjE f h.1) (Expr.id v'))
            (Expr.tensor (Expr.id u) (M.adjE g h.2)))
          (Expr.maskComp (!(m 0))
            (Expr.maskComp (!(m 1)) (M.adjFlip f h.1 fun j => m (1 + j)) (fun _ => true)
              (Expr.arity (M.adjE f h.1)))
            (Expr.maskComp (!(m (1 + Expr.arity f))) (fun _ => true)
              (M.adjFlip g h.2 fun j => m (1 + Expr.arity f + j)) (Expr.arity (Expr.id (S := S) u)))
            (Expr.arity (Expr.tensor (M.adjE f h.1) (Expr.id v'))))
          (ℓ.1, (Expr.top f ℓ.2.1, M.adjLM f h.1 ℓ.2.1, (1 : G)), (Expr.top g ℓ.2.2, (1 : G), M.adjLM g h.2 ℓ.2.2))
      rw [Expr.twInvAt_comp_maskComp, Expr.twInvAt_tensor_maskComp, Expr.twInvAt_tensor_maskComp, ef, eg,
        Expr.top_twInvAt, Expr.top_twInvAt]
      simp only [hid]
      have e0 := Expr.twInvIf_twInvIf act hinv hact hone (nodeTwist σ (u ++ u') (v ++ v') ρ) (m 0) ℓ.1
      have e1 := Expr.twInvIf_twInvIf act hinv hact hone (nodeTwist σ u v (leftLift σ v' ρ)) (m (1 + 0))
        (Expr.top f ℓ.2.1)
      have e2 := Expr.twInvIf_twInvIf act hinv hact hone (nodeTwist σ u' v' ρ) (m (1 + Expr.arity f + 0))
        (Expr.top g ℓ.2.2)
      rw [← ht0] at e0
      rw [← ht1] at e1
      rw [← ht2] at e2
      rw [e0, e1, e2]
      simp only [Nat.add_zero]

end LiftMirrors

end SymPlGH.Evaluation.Odd.Record
