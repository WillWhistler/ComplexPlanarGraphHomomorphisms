module

public import SymPlGH.Paper.Section14PlusDiscC1KeyFacts
public import SymPlGH.Paper.Section14PlusKeyDiscWrap

/-!
# The numbers of the legs of the arrangement of a body (Lemma 14.50, in the proof of Lemma 14.36)

The local data of a key of Rule 1 read the numbers of the front only at the legs of the arrangement of its body and at
its last leg: the numbers at the fronts of the discs of the body enter only the discs. So local labels read off
numbers that agree at the positions of the legs (`c1LegPos`) have the same legs (`c1LegLocEq_c1LocalOf_nums`), and the
local data of a key agree at labels with the same labels at the legs and numbers with the same numbers at the legs
(`c1KeyDatum_eq_nums`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite (Body Disc)
open PlanarCounting.Statement (ExactFieldPresentation)

section Legs

variable {n : ℕ} {S : CouponSignature n} {readers : Fin n → ℕ} {G : Type} {W A : Type}

/-- **Numbers of a front that agree at the legs of the arrangement of a body**: at a disc of the body the numbers of
its front are free, at a leg they agree, and at the end of the body (or where the expression is no tensor product) all
the numbers agree. -/
def legTwAgree : Body W A → ∀ {u v : List (Fin n)}, Expr S u v → TSel readers → TSel readers → Prop
  | .disc _ r, _, _, .tensor (v := v) _ e₂, tw, tw' => legTwAgree r e₂ (tw.drop v.length) (tw'.drop v.length)
  | .leg _ r, _, _, .tensor (v := v) _ e₂, tw, tw' =>
      tw.take v.length = tw'.take v.length ∧ legTwAgree r e₂ (tw.drop v.length) (tw'.drop v.length)
  | _, _, _, _, tw, tw' => tw = tw'

/-- **The local labels of the arrangement of a body have the same legs** at labels with the same labels at the legs
and numbers with the same numbers at the legs. -/
theorem c1LegLocEq_c1LocalOf_nums : ∀ (b : Body W A) {u v : List (Fin n)} (e : Expr S u v)
    (μ μ' : Expr.Labels G readers e) (tw tw' : TSel readers) (h : tw.letters = v) (h' : tw'.letters = v),
    legLabsEq b e μ μ' → legTwAgree b e tw tw' →
      c1LegLocEq (c1FrontOf b e) (c1LocalOf b e μ tw h) (c1LocalOf b e μ' tw' h')
  | .nil, _, _, _, _, _, _, _, _, _, hl, ht => by
      subst hl ht
      rfl
  | .disc _ r, _, _, .tensor _ e₂, μ, μ', tw, tw', h, h', hl, ht =>
      ⟨trivial, c1LegLocEq_c1LocalOf_nums r e₂ μ.2.2 μ'.2.2 _ _ _ _ hl ht⟩
  | .disc _ _, _, _, .coupon _, _, _, _, _, _, _, hl, ht => by
      subst hl ht
      rfl
  | .disc _ _, _, _, .id _, _, _, _, _, _, _, hl, ht => by
      subst hl ht
      rfl
  | .disc _ _, _, _, .read _, _, _, _, _, _, _, hl, ht => by
      subst hl ht
      rfl
  | .disc _ _, _, _, .comp _ _, _, _, _, _, _, _, hl, ht => by
      subst hl ht
      rfl
  | .leg _ r, _, _, .tensor _ e₂, μ, μ', tw, tw', h, h', hl, ht => by
      refine ⟨?_, c1LegLocEq_c1LocalOf_nums r e₂ μ.2.2 μ'.2.2 _ _ _ _ hl.2 ht.2⟩
      change (μ.2.1, tselTake tw h) = (μ'.2.1, tselTake tw' h')
      rw [hl.1]
      exact congrArg _ (Subtype.ext ht.1)
  | .leg _ _, _, _, .coupon _, _, _, _, _, _, _, hl, ht => by
      subst hl ht
      rfl
  | .leg _ _, _, _, .id _, _, _, _, _, _, _, hl, ht => by
      subst hl ht
      rfl
  | .leg _ _, _, _, .read _, _, _, _, _, _, _, hl, ht => by
      subst hl ht
      rfl
  | .leg _ _, _, _, .comp _ _, _, _, _, _, _, _, hl, ht => by
      subst hl ht
      rfl

/-- **The positions of the front at the legs of the arrangement of a body**: at a disc of the body none of the
positions of its front, at a leg all of them, at the end of the body all the positions. -/
def c1LegPos : Body W A → ∀ {u v : List (Fin n)}, Expr S u v → List ℕ
  | .disc _ r, _, _, .tensor (v := v) _ e₂ => (c1LegPos r e₂).map (· + v.length)
  | .leg _ r, _, _, .tensor (v := v) _ e₂ => List.range v.length ++ (c1LegPos r e₂).map (· + v.length)
  | _, _, v, _ => List.range v.length

theorem frontOfNums_take : ∀ (ls : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)) (k : ℕ),
    (frontOfNums ls f).take k = frontOfNums (ls.take k) f
  | [], _, _ => by simp [frontOfNums]
  | _ :: _, _, 0 => by simp [frontOfNums]
  | a :: w, f, k + 1 => by
      change (⟨a, f 0 a⟩ :: frontOfNums w (fun m => f (m + 1)) : TSel readers).take (k + 1) =
        ⟨a, f 0 a⟩ :: frontOfNums (w.take k) (fun m => f (m + 1))
      rw [List.take_succ_cons, frontOfNums_take w _ k]

theorem frontOfNums_drop : ∀ (ls : List (Fin n)) (f : ℕ → ∀ a, Fin (readers a)) (k : ℕ),
    (frontOfNums ls f).drop k = frontOfNums (ls.drop k) (fun m => f (m + k))
  | [], _, _ => by simp [frontOfNums]
  | _ :: _, _, 0 => by simp [frontOfNums]
  | a :: w, f, k + 1 => by
      change (⟨a, f 0 a⟩ :: frontOfNums w (fun m => f (m + 1)) : TSel readers).drop (k + 1) = _
      rw [List.drop_succ_cons, frontOfNums_drop w _ k]
      simp only [List.drop_succ_cons, Nat.add_assoc]

theorem frontOfNums_congr_pos : ∀ (ls : List (Fin n))
    (f f' : ℕ → ∀ a, Fin (readers a)), (∀ m < ls.length, f m = f' m) → frontOfNums ls f = frontOfNums ls f'
  | [], _, _, _ => rfl
  | a :: w, f, f', h => by
      change (⟨a, f 0 a⟩ :: frontOfNums w (fun k => f (k + 1)) : TSel readers) =
        ⟨a, f' 0 a⟩ :: frontOfNums w (fun k => f' (k + 1))
      rw [h 0 (by simp), frontOfNums_congr_pos w (fun k => f (k + 1)) (fun k => f' (k + 1))
        (fun m hm => h (m + 1) (by simp; omega))]

/-- **Numbers of a front that agree at the positions of the legs agree at the legs.** -/
theorem legTwAgree_of_legPos : ∀ (b : Body W A) {u v : List (Fin n)} (e : Expr S u v)
    (f f' : ℕ → ∀ a, Fin (readers a)), (∀ m ∈ c1LegPos b e, f m = f' m) →
      legTwAgree b e (frontOfNums v f) (frontOfNums v f')
  | .nil, _, v, _, f, f', h => frontOfNums_congr_pos v f f' fun m hm => h m (List.mem_range.mpr hm)
  | .disc _ r, _, _, .tensor (v := v) (v' := v') _ e₂, f, f', h => by
      change legTwAgree r e₂ ((frontOfNums (v ++ v') f).drop v.length) ((frontOfNums (v ++ v') f').drop v.length)
      rw [frontOfNums_drop, frontOfNums_drop, List.drop_left]
      exact legTwAgree_of_legPos r e₂ _ _ fun m hm => h (m + v.length) (List.mem_map.mpr ⟨m, hm, rfl⟩)
  | .disc _ _, _, _, .coupon _, f, f', h => frontOfNums_congr_pos _ f f' fun m hm => h m (List.mem_range.mpr hm)
  | .disc _ _, _, _, .id _, f, f', h => frontOfNums_congr_pos _ f f' fun m hm => h m (List.mem_range.mpr hm)
  | .disc _ _, _, _, .read _, f, f', h => frontOfNums_congr_pos _ f f' fun m hm => h m (List.mem_range.mpr hm)
  | .disc _ _, _, _, .comp _ _, f, f', h => frontOfNums_congr_pos _ f f' fun m hm => h m (List.mem_range.mpr hm)
  | .leg _ r, _, _, .tensor (v := v) (v' := v') _ e₂, f, f', h => by
      refine ⟨?_, ?_⟩
      · rw [frontOfNums_take, frontOfNums_take, List.take_left]
        exact frontOfNums_congr_pos v f f' fun m hm => h m (List.mem_append_left _ (List.mem_range.mpr hm))
      · rw [frontOfNums_drop, frontOfNums_drop, List.drop_left]
        exact legTwAgree_of_legPos r e₂ _ _ fun m hm =>
          h (m + v.length) (List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩))
  | .leg _ _, _, _, .coupon _, f, f', h => frontOfNums_congr_pos _ f f' fun m hm => h m (List.mem_range.mpr hm)
  | .leg _ _, _, _, .id _, f, f', h => frontOfNums_congr_pos _ f f' fun m hm => h m (List.mem_range.mpr hm)
  | .leg _ _, _, _, .read _, f, f', h => frontOfNums_congr_pos _ f f' fun m hm => h m (List.mem_range.mpr hm)
  | .leg _ _, _, _, .comp _ _, f, f', h => frontOfNums_congr_pos _ f f' fun m hm => h m (List.mem_range.mpr hm)

end Legs

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  {W A : Type} (hw : Disc W A → List (Fin n) × List (Fin n)) (lw : List W → List (Fin n)) (b : Body W A)
  {u w v : List (Fin n)} (eΛ : Expr S u w) (eb : Expr S w v) {a : ArrCode n} (harr : arrOf hw lw b eb = some a)

/-- **The local data of a key agree** (the legs with their holes erased and the last leg) at labels with the same
labels at the legs of the body and numbers with the same numbers at the legs. -/
theorem c1KeyDatum_eq_nums (ρ : H) (μ μ' : Expr.Labels R.Perms readers (Expr.comp eΛ eb)) (tw tw' : TSel readers)
    (htw : tw.letters = v) (htw' : tw'.letters = v) (hl : legLabsEq b eb μ.2.2 μ'.2.2) (ht : legTwAgree b eb tw tw') :
    eraseHoles (c1RItems (M := M) T hreaders ρ a.1 a.2 (c1KeyLab hw lw b eΛ eb harr μ tw htw)) =
        eraseHoles (c1RItems (M := M) T hreaders ρ a.1 a.2 (c1KeyLab hw lw b eΛ eb harr μ' tw' htw')) ∧
      c1RTailOf a.1 a.2 (c1KeyLab hw lw b eΛ eb harr μ tw htw) =
        c1RTailOf a.1 a.2 (c1KeyLab hw lw b eΛ eb harr μ' tw' htw') :=
  c1RItems_eq_of_legLocEq T hreaders ρ a.1 a.2 _ _
    ((c1LegLocEq_cast (arrOf_decode hw lw b eb harr).symm _ _).mpr
      (c1LegLocEq_c1LocalOf_nums b eb μ.2.2 μ'.2.2 tw tw' htw htw' hl ht))

end Lifted

end SymPlGH.Paper.Section14Record
