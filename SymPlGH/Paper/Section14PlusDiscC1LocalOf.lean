module

public import SymPlGH.Paper.Section14PlusDiscC1CondFactor
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC1

/-!
# The tensor products of the arrangement of a body read off its labels (Lemma 14.50, in the proof of Lemma 14.36)

At the local labels of the arrangement of a body read off labels `μ` of its expression (`c1LocalOf`), the list at the
top of the arrangement is the top label of `μ` (`topList_c1LocalOf`), and the tensor products of the arrangement
compose (`c1TensorsAgree`) where the tensor products along the right spine of the expression carry the lists their
arms force (`tensorSpine`, `c1TensorsAgree_c1LocalOf`). Consistent labels have this property
(`tensorSpine_of_consistent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite (Body)
open PlanarCounting.Statement (ExactFieldPresentation)

section Spine

variable {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {G : Type} [Mul G] {H : Type} [Group H]
  (σ : Fin n → H) (act : H → G → G)

/-- **The tensor products along the right spine of an expression carry the lists their arms force** at the right lift
`ρ`: at a tensor product `f ⊗ g` the list `top f · act t_f (top g)`, and the same for `g` at `ρ`. -/
def tensorSpine : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e → Prop
  | ρ, _, _, .tensor (u := u) (v := v) (v' := v') f g, μ =>
      μ.1 = Expr.top f μ.2.1 * act (nodeTwist σ u v (leftLift σ v' ρ)) (Expr.top g μ.2.2) ∧ tensorSpine ρ g μ.2.2
  | _, _, _, .coupon _, _ => True
  | _, _, _, .id _, _ => True
  | _, _, _, .read _, _ => True
  | _, _, _, .comp _ _, _ => True

end Spine

section Front

variable {W A : Type} {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {G : Type}

/-- **The list at the top of the arrangement of a body is the top label of the expression.** -/
theorem topList_c1LocalOf : ∀ (b : Body W A) {u v : List (Fin n)} (e : Expr S u v) (μ : Expr.Labels G readers e)
    (tw : TSel readers) (h : tw.letters = v), (c1FrontOf b e).topList (c1LocalOf b e μ tw h) = Expr.top e μ
  | .nil, _, _, _, _, _, _ => rfl
  | .disc _ _, _, _, .tensor _ _, _, _, _ => rfl
  | .disc _ _, _, _, .coupon _, _, _, _ => rfl
  | .disc _ _, _, _, .id _, _, _, _ => rfl
  | .disc _ _, _, _, .read _, _, _, _ => rfl
  | .disc _ _, _, _, .comp _ _, _, _, _ => rfl
  | .leg _ _, _, _, .tensor _ _, _, _, _ => rfl
  | .leg _ _, _, _, .coupon _, _, _, _ => rfl
  | .leg _ _, _, _, .id _, _, _, _ => rfl
  | .leg _ _, _, _, .read _, _, _, _ => rfl
  | .leg _ _, _, _, .comp _ _, _, _, _ => rfl

end Front

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ} (act : H → R.Perms → R.Perms) {W A' : Type}

/-- **The tensor products of the arrangement of a body compose** at the local labels read off labels of its
expression whose right spine carries the lists its arms force. -/
theorem c1TensorsAgree_c1LocalOf : ∀ (ρ : H) (b : Body W A') {u v : List (Fin n)} (e : Expr S u v)
    (μ : Expr.Labels R.Perms readers e) (tw : TSel readers) (h : tw.letters = v),
    tensorSpine T.σ act ρ e μ → c1TensorsAgree T act ρ (c1FrontOf b e) (c1LocalOf b e μ tw h)
  | _, .nil, _, _, .tensor _ _, _, _, _, _ => trivial
  | _, .nil, _, _, .coupon _, _, _, _, _ => trivial
  | _, .nil, _, _, .id _, _, _, _, _ => trivial
  | _, .nil, _, _, .read _, _, _, _, _ => trivial
  | _, .nil, _, _, .comp _ _, _, _, _, _ => trivial
  | ρ, .disc _ r, _, _, .tensor e₁ e₂, μ, tw, h, hs => by
      refine ⟨trivial, c1TensorsAgree_c1LocalOf ρ r e₂ μ.2.2 _ _ hs.2, ?_⟩
      change μ.1 = Expr.top e₁ μ.2.1 * act _
        ((c1FrontOf r e₂).topList (c1LocalOf r e₂ μ.2.2 (tselDrop tw h).1 (tselDrop tw h).2))
      rw [topList_c1LocalOf]
      exact hs.1
  | _, .disc _ _, _, _, .coupon _, _, _, _, _ => trivial
  | _, .disc _ _, _, _, .id _, _, _, _, _ => trivial
  | _, .disc _ _, _, _, .read _, _, _, _, _ => trivial
  | _, .disc _ _, _, _, .comp _ _, _, _, _, _ => trivial
  | ρ, .leg _ r, _, _, .tensor e₁ e₂, μ, tw, h, hs => by
      refine ⟨trivial, c1TensorsAgree_c1LocalOf ρ r e₂ μ.2.2 _ _ hs.2, ?_⟩
      change μ.1 = Expr.top e₁ μ.2.1 * act _
        ((c1FrontOf r e₂).topList (c1LocalOf r e₂ μ.2.2 (tselDrop tw h).1 (tselDrop tw h).2))
      rw [topList_c1LocalOf]
      exact hs.1
  | _, .leg _ _, _, _, .coupon _, _, _, _, _ => trivial
  | _, .leg _ _, _, _, .id _, _, _, _, _ => trivial
  | _, .leg _ _, _, _, .read _, _, _, _, _ => trivial
  | _, .leg _ _, _, _, .comp _ _, _, _, _, _ => trivial

/-- **Consistent labels carry the lists their arms force along the right spine.** -/
theorem tensorSpine_of_consistent : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (μ : Expr.Labels R.Perms readers e),
    R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e μ → tensorSpine T.σ act ρ e μ
  | ρ, _, _, .tensor _ g, μ, hc => ⟨hc.2.2, tensorSpine_of_consistent ρ g μ.2.2 hc.2.1⟩
  | _, _, _, .coupon _, _, _ => trivial
  | _, _, _, .id _, _, _ => trivial
  | _, _, _, .read _, _, _ => trivial
  | _, _, _, .comp _ _, _, _ => trivial

/-- **The list of a disc of Rule 1 from the lists of its arms** at the local labels of the arrangement of its body:
where the composite `comp Λ' e` carries `top e · act t (top Λ')`, the list of the disc is the product of the list of
the arrangement and of `Λ'`. -/
theorem c1Top_c1LocalOf (ρ : H) (b : Body W A') {u w v : List (Fin n)} (Λ' : Expr S u w) (e : Expr S w v)
    (k : R.Perms) (μΛ : Expr.Labels R.Perms readers Λ') (μ : Expr.Labels R.Perms readers e) (tw : TSel readers)
    (h : tw.letters = v) (hk : k = Expr.top e μ * act (nodeTwist T.σ w v ρ) (Expr.top Λ' μΛ)) :
    k = (c1FrontOf b e).topList (c1LocalOf b e μ tw h) * act (nodeTwist T.σ w v ρ) (Expr.top Λ' μΛ) := by
  rw [topList_c1LocalOf]
  exact hk

end Lifted

end SymPlGH.Paper.Section14Record
