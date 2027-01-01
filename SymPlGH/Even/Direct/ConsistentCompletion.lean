module

public import SymPlGH.Even.Direct.WordCoordsVars
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomain
public import SymPlGH.Even.Direct.Route.RouteTextKinds
public import SymPlGH.Evaluation.Odd.Record.Even.EvenOracleTurns

/-!
# The consistent completion of the labels of the variables and of the turn slots

Lemmas 14.34, 14.36 and 14.37. A tuple of the domain of the entry and a turn tuple whose
labels are slots of the readers of the word nodes have a common labelling of the expansion that is consistent at the
lifts (`exists_consistent_agrees`): the prescribed member at every occurrence, the prescribed slot at every reader,
the unit at every other coupon, identity and reader list, and at every composite or tensor product the list its arms
force (`fillL`). A natural occurrence carries the identity because the domain asks it at the right lift of the
occurrence, which is the lift at which the consistency reads its coupon (`occLifts_couponLifts`, the instance at the
lifts of `occAt_couponAt`: the reading of states moved by the words on the compressed expression meets the coupons of
the expansion read at the states moved by their output words, `Expr.couponAt`). The coordinates of
the variables and those of the turn slots have no common element, so the two prescriptions never meet. The turn tuple
read from a fitting oracle has slots of the readers of the word nodes when every oracle value at a word node reads the
letters of the readers of its expansion (`forall₂_kindIdx_oracleTurns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr WordProgram RouteDom castSource kindCode)

variable {n : ℕ} {S : CouponSignature n}

namespace Expr

/-- The kind indices of a composite, shifted by one, are those of its two factors. -/
theorem getElem?_kindIdx_comp {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (p : ℕ) :
    (kindIdx (comp f g))[p + 1]? = (kindIdx f ++ kindIdx g)[p]? := rfl

/-- The kind indices of a tensor, shifted by one, are those of its two factors. -/
theorem getElem?_kindIdx_tensor {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (p : ℕ) :
    (kindIdx (tensor f g))[p + 1]? = (kindIdx f ++ kindIdx g)[p]? := rfl

variable {H : Type} [Group H] (σ : Fin n → H)

/-- **The coupons of an expression with their states**: the coordinate of the label of every coupon, the coupon and
the state at which it is read, from the state `β` of the root; a composite keeps the state for both arms, and in a
tensor product the first arm is read at the state `act v' β` moved by the output word `v'` of the second. -/
def couponAt {B : Type} (act : List (Fin n) → B → B) :
    B → ∀ {u v : List (Fin n)}, Expr S u v → List (ℕ × Fin S.coupons × B)
  | β, _, _, coupon k => [(0, k, β)]
  | _, _, _, id _ => []
  | _, _, _, read _ => []
  | β, _, _, comp f g => (couponAt act β f).map (fun t => (t.1 + 1, t.2)) ++
      (couponAt act β g).map (fun t => (t.1 + (1 + arity f), t.2))
  | β, _, _, tensor (v' := v') f g => (couponAt act (act v' β) f).map (fun t => (t.1 + 1, t.2)) ++
      (couponAt act β g).map (fun t => (t.1 + (1 + arity f), t.2))

section Action

variable {B : Type} (act : List (Fin n) → B → B)

/-- Casting the source does not change the coupon at a position. -/
theorem couponAt_castSource {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (β : B) :
    couponAt act β (castSource h e) = couponAt act β e := by
  subst h
  rfl

/-- The coupons are labels of the expression, of the kind of a slot permutation. -/
theorem couponAt_spec : ∀ (β : B) {u v : List (Fin n)} (e : Expr S u v),
    ∀ t ∈ couponAt act β e, t.1 < arity e ∧ (kindIdx e)[t.1]? = some 0
  | β, _, _, coupon k, t, ht => by
      simp only [couponAt, List.mem_singleton] at ht
      subst ht
      exact ⟨by simp [arity], rfl⟩
  | _, _, _, id _, t, ht => by simp [couponAt] at ht
  | _, _, _, read _, t, ht => by simp [couponAt] at ht
  | β, _, _, comp f g, t, ht => by
      simp only [couponAt, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · obtain ⟨h1, h2⟩ := couponAt_spec β f t' ht'
        refine ⟨by simp only [arity]; omega, ?_⟩
        rw [getElem?_kindIdx_comp, List.getElem?_append_left (by rw [length_kindIdx]; exact h1)]
        exact h2
      · obtain ⟨h1, h2⟩ := couponAt_spec β g t' ht'
        refine ⟨by simp only [arity]; omega, ?_⟩
        dsimp only
        rw [← length_kindIdx f]
        exact (SymPlGH.Record.Direct.getElem?_kindIdx_append_right 0 _ _ t'.1).trans h2
  | β, _, _, tensor (v' := v') f g, t, ht => by
      simp only [couponAt, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · obtain ⟨h1, h2⟩ := couponAt_spec (act v' β) f t' ht'
        refine ⟨by simp only [arity]; omega, ?_⟩
        rw [getElem?_kindIdx_tensor, List.getElem?_append_left (by rw [length_kindIdx]; exact h1)]
        exact h2
      · obtain ⟨h1, h2⟩ := couponAt_spec β g t' ht'
        refine ⟨by simp only [arity]; omega, ?_⟩
        dsimp only
        rw [← length_kindIdx f]
        exact (SymPlGH.Record.Direct.getElem?_kindIdx_append_right 0 _ _ t'.1).trans h2

/-- **A map of the states intertwining two actions carries the coupons of one reading to those of the other.** -/
theorem couponAt_map {B' : Type} (act' : List (Fin n) → B' → B') (φ : B → B')
    (hφ : ∀ w b, φ (act w b) = act' w (φ b)) :
    ∀ (β : B) {u v : List (Fin n)} (e : Expr S u v),
      couponAt act' (φ β) e = (couponAt act β e).map fun t => (t.1, t.2.1, φ t.2.2)
  | _, _, _, coupon _ => rfl
  | _, _, _, id _ => rfl
  | _, _, _, read _ => rfl
  | β, _, _, comp f g => by
      simp only [couponAt, List.map_append, List.map_map, couponAt_map act' φ hφ β f, couponAt_map act' φ hφ β g]
      rfl
  | β, _, _, tensor (v' := v') f g => by
      simp only [couponAt]
      rw [← hφ, couponAt_map act' φ hφ (act v' β) f, couponAt_map act' φ hφ β g]
      simp only [List.map_append, List.map_map]
      rfl

end Action

/-- **The coupons of an expression with their lifts**: the coordinate of the label of every coupon, the coupon and
its right lift, read from the right lift `ρ` of the root; a composite keeps the right lift for both arms, and in a
tensor product the first arm is read at the left lift of the output of the second. -/
def couponLifts : H → ∀ {u v : List (Fin n)}, Expr S u v → List (ℕ × Fin S.coupons × H)
  | ρ, _, _, coupon k => [(0, k, ρ)]
  | _, _, _, id _ => []
  | _, _, _, read _ => []
  | ρ, _, _, comp f g => (couponLifts ρ f).map (fun t => (t.1 + 1, t.2)) ++
      (couponLifts ρ g).map (fun t => (t.1 + (1 + arity f), t.2))
  | ρ, _, _, tensor (v' := v') f g => (couponLifts (leftLift σ v' ρ) f).map (fun t => (t.1 + 1, t.2)) ++
      (couponLifts ρ g).map (fun t => (t.1 + (1 + arity f), t.2))

/-- **The coupons with their lifts are the coupons with their states moved by the words**, a word moving a right lift
to its left lift. -/
theorem couponLifts_eq_couponAt : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v),
    couponLifts σ ρ e = couponAt (leftLift σ) ρ e
  | _, _, _, coupon _ => rfl
  | _, _, _, id _ => rfl
  | _, _, _, read _ => rfl
  | ρ, _, _, comp f g => by
      simp only [couponLifts, couponAt, couponLifts_eq_couponAt ρ f, couponLifts_eq_couponAt ρ g]
  | ρ, _, _, tensor (v' := v') f g => by
      simp only [couponLifts, couponAt, couponLifts_eq_couponAt (leftLift σ v' ρ) f, couponLifts_eq_couponAt ρ g]

/-- The coupons are labels of the expression, of the kind of a slot permutation. -/
theorem couponLifts_spec (ρ : H) {u v : List (Fin n)} (e : Expr S u v) :
    ∀ t ∈ couponLifts σ ρ e, t.1 < arity e ∧ (kindIdx e)[t.1]? = some 0 := by
  rw [couponLifts_eq_couponAt]
  exact couponAt_spec _ ρ e

/-- One coupon at a coordinate: two coupons of an expression at the same coordinate are the same, at the same
lift. -/
theorem couponLifts_unique : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v),
    ∀ t ∈ couponLifts σ ρ e, ∀ t' ∈ couponLifts σ ρ e, t.1 = t'.1 → t = t'
  | ρ, _, _, coupon k, t, ht, t', ht', _ => by
      simp only [couponLifts, List.mem_singleton] at ht ht'
      rw [ht, ht']
  | _, _, _, id _, t, ht, _, _, _ => by simp [couponLifts] at ht
  | _, _, _, read _, t, ht, _, _, _ => by simp [couponLifts] at ht
  | ρ, _, _, comp f g, t, ht, t', ht', he => by
      simp only [couponLifts, List.mem_append, List.mem_map] at ht ht'
      rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;> rcases ht' with ⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩
      · rw [couponLifts_unique ρ f s hs s' hs' (by simp only at he; omega)]
      · have := (couponLifts_spec σ ρ f s hs).1; simp only at he; omega
      · have := (couponLifts_spec σ ρ f s' hs').1; simp only at he; omega
      · rw [couponLifts_unique ρ g s hs s' hs' (by simp only at he; omega)]
  | ρ, _, _, tensor (v' := v') f g, t, ht, t', ht', he => by
      simp only [couponLifts, List.mem_append, List.mem_map] at ht ht'
      rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;> rcases ht' with ⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩
      · rw [couponLifts_unique (leftLift σ v' ρ) f s hs s' hs' (by simp only at he; omega)]
      · have := (couponLifts_spec σ (leftLift σ v' ρ) f s hs).1; simp only at he; omega
      · have := (couponLifts_spec σ (leftLift σ v' ρ) f s' hs').1; simp only at he; omega
      · rw [couponLifts_unique ρ g s hs s' hs' (by simp only at he; omega)]

end Expr

/-! ## The completion of prescribed labels -/

section Fill

variable {H : Type} [Group H] (σ : Fin n → H) {G : Type} [Group G] {d : ℕ} (code : G ↪ Fin d)
  {readers : Fin n → ℕ} (hpos : ∀ a, 0 < readers a) (act : H → G → G)

/-- The member a code decodes to, the unit when it is not a code. -/
def decMember (t : Fin d) : G := (Expr.decodePerm code t).getD 1

/-- The slot of the letter `a` a code reads, the first slot when it is too large. -/
def decSlot (a : Fin n) (t : Fin d) : Fin (readers a) :=
  if h : t.val < readers a then ⟨t.val, h⟩ else ⟨0, hpos a⟩

/-- Decoding the code of a member gives the member. -/
theorem decMember_code (g : G) : decMember code (code g) = g := by
  simp [decMember, Expr.decodePerm_code]

/-- **The completion of prescribed labels** at the right lift `ρ` (`pres i`: the label prescribed at the coordinate
`i`, if any): the prescribed member at every coupon, the prescribed slot at every reader, the unit at every other
coupon, identity and reader list, and at every composite or tensor product the list its arms force under the twists
of the lifts. -/
def fillL : (ℕ → Option (Fin d)) → H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels G readers e
  | pres, _, _, _, .coupon _ => ((pres 0).map (decMember code)).getD 1
  | _, _, _, _, .id _ => 1
  | pres, _, _, _, .read a => (1, ((pres 1).map (decSlot hpos a)).getD ⟨0, hpos a⟩)
  | pres, ρ, _, _, .comp (v := v) (w := w) f g =>
      (Expr.top g (fillL (fun i => pres (i + (1 + Expr.arity f))) ρ g) *
          act (nodeTwist σ v w ρ) (Expr.top f (fillL (fun i => pres (i + 1)) ρ f)),
        fillL (fun i => pres (i + 1)) ρ f, fillL (fun i => pres (i + (1 + Expr.arity f))) ρ g)
  | pres, ρ, _, _, .tensor (u := u) (v := v) (v' := v') f g =>
      (Expr.top f (fillL (fun i => pres (i + 1)) (leftLift σ v' ρ) f) *
          act (nodeTwist σ u v (leftLift σ v' ρ))
            (Expr.top g (fillL (fun i => pres (i + (1 + Expr.arity f))) ρ g)),
        fillL (fun i => pres (i + 1)) (leftLift σ v' ρ) f, fillL (fun i => pres (i + (1 + Expr.arity f))) ρ g)

variable (hrL : ∀ a, readers a ≤ d)

/-- The code of the completion at the label of a coupon is the prescribed member. -/
theorem getElem?_encode_fillL_coupon : ∀ (pres : ℕ → Option (Fin d)) (ρ : H) {u v : List (Fin n)} (e : Expr S u v),
    ∀ t ∈ Expr.couponLifts σ ρ e, (Expr.encode code hrL e (fillL σ code hpos act pres ρ e))[t.1]? =
      some (code (((pres t.1).map (decMember code)).getD 1))
  | pres, ρ, _, _, .coupon k, t, ht => by
      simp only [Expr.couponLifts, List.mem_singleton] at ht
      subst ht
      rfl
  | _, _, _, _, .id _, t, ht => by simp [Expr.couponLifts] at ht
  | _, _, _, _, .read _, t, ht => by simp [Expr.couponLifts] at ht
  | pres, ρ, _, _, .comp f g, t, ht => by
      simp only [Expr.couponLifts, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · have hb := (Expr.couponLifts_spec σ ρ f t' ht').1
        have ih := getElem?_encode_fillL_coupon (fun i => pres (i + 1)) ρ f t' ht'
        dsimp only
        simp only [fillL, Expr.encode, List.getElem?_cons_succ]
        rw [List.getElem?_append_left (by rw [Expr.length_encode]; exact hb)]
        exact ih
      · have ih := getElem?_encode_fillL_coupon (fun i => pres (i + (1 + Expr.arity f))) ρ g t' ht'
        dsimp only
        conv_lhs => rw [show t'.1 + (1 + Expr.arity f) = (t'.1 + Expr.arity f) + 1 by omega]
        simp only [fillL, Expr.encode, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by rw [Expr.length_encode]; omega), Expr.length_encode,
          Nat.add_sub_cancel]
        exact ih
  | pres, ρ, _, _, .tensor (v' := v') f g, t, ht => by
      simp only [Expr.couponLifts, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨t', ht', rfl⟩ | ⟨t', ht', rfl⟩
      · have hb := (Expr.couponLifts_spec σ (leftLift σ v' ρ) f t' ht').1
        have ih := getElem?_encode_fillL_coupon (fun i => pres (i + 1)) (leftLift σ v' ρ) f t' ht'
        dsimp only
        simp only [fillL, Expr.encode, List.getElem?_cons_succ]
        rw [List.getElem?_append_left (by rw [Expr.length_encode]; exact hb)]
        exact ih
      · have ih := getElem?_encode_fillL_coupon (fun i => pres (i + (1 + Expr.arity f))) ρ g t' ht'
        dsimp only
        conv_lhs => rw [show t'.1 + (1 + Expr.arity f) = (t'.1 + Expr.arity f) + 1 by omega]
        simp only [fillL, Expr.encode, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by rw [Expr.length_encode]; omega), Expr.length_encode,
          Nat.add_sub_cancel]
        exact ih

/-- The code of the completion at the slot of a reader of the letter `a` is the prescribed slot. -/
theorem getElem?_encode_fillL_reader : ∀ (pres : ℕ → Option (Fin d)) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (p : ℕ) (a : Fin n), (Expr.kindIdx e)[p]? = some a.succ →
      (Expr.encode code hrL e (fillL σ code hpos act pres ρ e))[p]? =
        some (Expr.readerLetter hrL (((pres p).map (decSlot hpos a)).getD ⟨0, hpos a⟩))
  | _, _, _, _, .coupon _, p, a, h => by
      rcases p with _ | p
      · simp only [Expr.kindIdx, List.getElem?_cons_zero, Option.some.injEq] at h
        exact absurd h.symm (Fin.succ_ne_zero a)
      · simp [Expr.kindIdx] at h
  | _, _, _, _, .id _, p, a, h => by
      rcases p with _ | p
      · simp only [Expr.kindIdx, List.getElem?_cons_zero, Option.some.injEq] at h
        exact absurd h.symm (Fin.succ_ne_zero a)
      · simp [Expr.kindIdx] at h
  | pres, ρ, _, _, .read b, p, a, h => by
      rcases p with _ | _ | p
      · simp only [Expr.kindIdx, List.getElem?_cons_zero, Option.some.injEq] at h
        exact absurd h.symm (Fin.succ_ne_zero a)
      · simp only [Expr.kindIdx, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Fin.succ_inj] at h
        subst h
        rfl
      · simp [Expr.kindIdx] at h
  | pres, ρ, _, _, .comp f g, p, a, h => by
      rcases p with _ | p
      · simp only [Expr.kindIdx, List.getElem?_cons_zero, Option.some.injEq] at h
        exact absurd h.symm (Fin.succ_ne_zero a)
      rw [Expr.getElem?_kindIdx_comp] at h
      simp only [fillL, Expr.encode, List.getElem?_cons_succ]
      by_cases hp : p < Expr.arity f
      · rw [List.getElem?_append_left (by rw [Expr.length_kindIdx]; exact hp)] at h
        rw [List.getElem?_append_left (by rw [Expr.length_encode]; exact hp)]
        exact getElem?_encode_fillL_reader (fun i => pres (i + 1)) ρ f p a h
      · rw [List.getElem?_append_right (by rw [Expr.length_kindIdx]; omega), Expr.length_kindIdx] at h
        rw [List.getElem?_append_right (by rw [Expr.length_encode]; omega), Expr.length_encode,
          getElem?_encode_fillL_reader (fun i => pres (i + (1 + Expr.arity f))) ρ g _ a h]
        rw [show p - Expr.arity f + (1 + Expr.arity f) = p + 1 by omega]
  | pres, ρ, _, _, .tensor (v' := v') f g, p, a, h => by
      rcases p with _ | p
      · simp only [Expr.kindIdx, List.getElem?_cons_zero, Option.some.injEq] at h
        exact absurd h.symm (Fin.succ_ne_zero a)
      rw [Expr.getElem?_kindIdx_tensor] at h
      simp only [fillL, Expr.encode, List.getElem?_cons_succ]
      by_cases hp : p < Expr.arity f
      · rw [List.getElem?_append_left (by rw [Expr.length_kindIdx]; exact hp)] at h
        rw [List.getElem?_append_left (by rw [Expr.length_encode]; exact hp)]
        exact getElem?_encode_fillL_reader (fun i => pres (i + 1)) (leftLift σ v' ρ) f p a h
      · rw [List.getElem?_append_right (by rw [Expr.length_kindIdx]; omega), Expr.length_kindIdx] at h
        rw [List.getElem?_append_right (by rw [Expr.length_encode]; omega), Expr.length_encode,
          getElem?_encode_fillL_reader (fun i => pres (i + (1 + Expr.arity f))) ρ g _ a h]
        rw [show p - Expr.arity f + (1 + Expr.arity f) = p + 1 by omega]

end Fill

namespace RecordDatum

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) {H : Type} [Group H]

/-- **The completion is consistent at the lifts** when no natural coupon is prescribed a member other than the
unit. -/
theorem liftConsistent_fillL (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) {d : ℕ} (code : R.Perms ↪ Fin d)
    {readers : Fin n → ℕ} (hpos : ∀ a, 0 < readers a) :
    ∀ (pres : ℕ → Option (Fin d)) (ρ : H) {u v : List (Fin n)} (e : Expr S u v),
      (∀ t ∈ Expr.couponLifts σ ρ e, R.LiftNatural laws dim σ P mat B t.2.2 t.2.1 →
        ((pres t.1).map (decMember code)).getD 1 = 1) →
      R.LiftConsistentNode laws dim σ P mat B act readers ρ e (fillL σ code hpos act pres ρ e)
  | _, ρ, _, _, .coupon k, h => fun hn => h (0, k, ρ) (List.mem_singleton_self _) hn
  | _, _, _, _, .id _, _ => rfl
  | _, _, _, _, .read _, _ => rfl
  | pres, ρ, _, _, .comp f g, h =>
      ⟨liftConsistent_fillL laws dim σ P mat B act code hpos (fun i => pres (i + 1)) ρ f fun t ht hn =>
          h (t.1 + 1, t.2) (List.mem_append_left _ (List.mem_map_of_mem ht)) hn,
        liftConsistent_fillL laws dim σ P mat B act code hpos (fun i => pres (i + (1 + Expr.arity f))) ρ g
          fun t ht hn => h (t.1 + (1 + Expr.arity f), t.2) (List.mem_append_right _ (List.mem_map_of_mem ht)) hn,
        rfl⟩
  | pres, ρ, _, _, .tensor (v' := v') f g, h =>
      ⟨liftConsistent_fillL laws dim σ P mat B act code hpos (fun i => pres (i + 1)) (leftLift σ v' ρ) f
          fun t ht hn => h (t.1 + 1, t.2) (List.mem_append_left _ (List.mem_map_of_mem ht)) hn,
        liftConsistent_fillL laws dim σ P mat B act code hpos (fun i => pres (i + (1 + Expr.arity f))) ρ g
          fun t ht hn => h (t.1 + (1 + Expr.arity f), t.2) (List.mem_append_right _ (List.mem_map_of_mem ht)) hn,
        rfl⟩

end RecordDatum

/-! ## The occurrences in the expansion -/

section Occurrences

variable {H : Type} [Group H] (σ : Fin n → H) (X : CompressedExpansion S) (ws : WordProgram) (outP : CExpr S → H)

/-- **Every occurrence sits at a coupon of the expansion, at its state**: the coordinate of an occurrence variable
is the label of a coupon of the expansion read at the state of the occurrence, when every compressed expression acts
on the states as the output word of its expansion. -/
theorem occAt_couponAt {B : Type} (act : CExpr S → B → B) (actW : List (Fin n) → B → B)
    (hact : ∀ (g : CExpr S) {E : Σ u v, OExpr S u v} {qs : List ℕ}, CExpr.expandVars X ws g = some (E, qs) →
      act g = actW E.2.1) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (β : B) (j : ℕ) (k : Fin S.coupons) (β' : B), (CExpr.occAt act β c)[j]? = some (some (k, β')) →
        ∃ p, ps[j]? = some p ∧ (p, k, β') ∈ Expr.couponAt actW β E.2.2
  | .occ kc, E, ps, hE, β, j, k, β', h => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
      obtain ⟨rfl, rfl⟩ := hE
      rcases j with _ | j
      · simp only [CExpr.occAt, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨0, rfl, List.mem_singleton_self _⟩
      · simp [CExpr.occAt] at h
  | .read _, E, ps, hE, β, j, k, β', h => by
      rcases j with _ | j <;> simp [CExpr.occAt] at h
  | .table _ _ _, _, _, _, _, _, _, _, h => by simp [CExpr.occAt] at h
  | .identity _, _, _, _, _, _, _, _, h => by simp [CExpr.occAt] at h
  | .cup _, _, _, _, _, _, _, _, h => by simp [CExpr.occAt] at h
  | .cap _, _, _, _, _, _, _, _, h => by simp [CExpr.occAt] at h
  | .select _, _, _, _, _, _, _, _, h => by
      simp only [CExpr.occAt, List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      simp at h
  | .comp f g, E, ps, hE, β, j, k, β', h => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf v' w e' pg hf hg
        split_ifs at hE with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have lf : (CExpr.occAt act β f).length = pf.length := by
          rw [CExpr.length_occAt, CExpr.length_varKinds X ws f hf]
        simp only [CExpr.occAt] at h
        by_cases hj : j < pf.length
        · rw [List.getElem?_append_left (by rw [lf]; exact hj)] at h
          obtain ⟨p, hp, hc⟩ := occAt_couponAt act actW hact f hf β j k β' h
          refine ⟨p + 1, ?_, List.mem_append_left _ (List.mem_map_of_mem (f := fun t => (t.1 + 1, t.2)) hc)⟩
          rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map, hp]
          rfl
        · rw [List.getElem?_append_right (by rw [lf]; omega), lf] at h
          obtain ⟨p, hp, hc⟩ := occAt_couponAt act actW hact g hg β _ k β' h
          refine ⟨p + (1 + Expr.arity e), ?_, List.mem_append_right _ ?_⟩
          · rw [List.getElem?_append_right (by simp; omega), List.length_map, List.getElem?_map, hp]
            rfl
          · rw [Expr.couponAt_castSource]
            exact List.mem_map_of_mem (f := fun t => (t.1 + (1 + Expr.arity e), t.2)) hc
      · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE, β, j, k, β', h => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have ho' : act g β = actW v' β := by
          rw [hact g hg]
        have lf : (CExpr.occAt act (actW v' β) f).length = pf.length := by
          rw [CExpr.length_occAt, CExpr.length_varKinds X ws f hf]
        simp only [CExpr.occAt, ho'] at h
        by_cases hj : j < pf.length
        · rw [List.getElem?_append_left (by rw [lf]; exact hj)] at h
          obtain ⟨p, hp, hc⟩ := occAt_couponAt act actW hact f hf (actW v' β) j k β' h
          refine ⟨p + 1, ?_, List.mem_append_left _ (List.mem_map_of_mem (f := fun t => (t.1 + 1, t.2)) hc)⟩
          rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map, hp]
          rfl
        · rw [List.getElem?_append_right (by rw [lf]; omega), lf] at h
          obtain ⟨p, hp, hc⟩ := occAt_couponAt act actW hact g hg β _ k β' h
          refine ⟨p + (1 + Expr.arity e), ?_, List.mem_append_right _ ?_⟩
          · rw [List.getElem?_append_right (by simp; omega), List.length_map, List.getElem?_map, hp]
            rfl
          · exact List.mem_map_of_mem (f := fun t => (t.1 + (1 + Expr.arity e), t.2)) hc
      · exact absurd hE (by simp)

/-- **Every occurrence sits at a coupon of the expansion, at its right lift**: the coordinate of an occurrence
variable is the label of a coupon of the expansion read at the right lift of the occurrence (the output permutation
`outP` being the permutation of the output word of the expansion). -/
theorem occLifts_couponLifts
    (houtP : ∀ (g : CExpr S) {E : Σ u v, OExpr S u v} {qs : List ℕ}, CExpr.expandVars X ws g = some (E, qs) →
      outP g = wordPerm σ E.2.1) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ (ρ : H) (j : ℕ) (k : Fin S.coupons) (ρ' : H), (CExpr.occLifts outP ρ c)[j]? = some (some (k, ρ')) →
        ∃ p, ps[j]? = some p ∧ (p, k, ρ') ∈ Expr.couponLifts σ ρ E.2.2 := by
  intro c E ps hE ρ j k ρ' h
  rw [Expr.couponLifts_eq_couponAt]
  rw [CExpr.occLifts_eq_occAt] at h
  exact occAt_couponAt X ws (fun g ρ => (outP g)⁻¹ * ρ) (leftLift σ)
    (fun g _ _ hg => by funext ρ; simp only [leftLift, houtP g hg]) c hE ρ j k ρ' h

end Occurrences

/-! ## The turn slots read from a fitting oracle -/

section Turns

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {d : ℕ}
  (hr : ∀ a, R.readerCount a ≤ d) (X : CompressedExpansion S) (ws : WordProgram) {wp : CExpr S → List ℕ}
  {A : SelAlg R} {O : ℕ → A.Sel} {Q : CExpr S → A.Sel → Prop} (readers : Fin n → ℕ)

/-- **The turn tuple read from a fitting oracle has slots of the readers of the word nodes**, when every oracle value
at a word node that fits it reads the letters of the readers of its expansion with slots below their reader counts. -/
theorem forall₂_kindIdx_oracleTurns
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (hQ : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ σt : A.Sel, (A.den σt).length = (wp c).length → Q c σt →
        List.Forall₂ (fun p t => ∃ a, (Expr.kindIdx E.2.2)[p]? = some a.succ ∧ t.val < readers a) (wp c)
          (selTurns hr (A.den σt))) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∀ off, OracleFits wp A O Q c off →
        List.Forall₂ (fun p t => ∃ a, (Expr.kindIdx E.2.2)[p]? = some a.succ ∧ t.val < readers a)
          (wordCoords ws X wp c) (oracleTurns hr A O c off)
  | .occ _, _, _, _, _, _ => .nil
  | .read _, _, _, _, _, _ => .nil
  | .select _, _, _, _, _, _ => .nil
  | .table l s t, _, _, hE, _, h => hQ (.table l s t) trivial hE _ h.1 h.2
  | .identity q, _, _, hE, _, h => hQ (.identity q) trivial hE _ h.1 h.2
  | .cup q, _, _, hE, _, h => hQ (.cup q) trivial hE _ h.1 h.2
  | .cap q, _, _, hE, _, h => hQ (.cap q) trivial hE _ h.1 h.2
  | .comp f g, E, ps, hE, off, h => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf v' w e' pg hf hg
        split_ifs at hE with hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have wf := wordCoords_lt ws hwb f hf
        simp only [wordCoords, oracleTurns]
        rw [arityC_eq ws hf]
        refine List.rel_append ?_ ?_
        · refine List.forall₂_map_left_iff.mpr (forall₂_imp_of_mem_left (fun p t hp ht => ?_)
            (forall₂_kindIdx_oracleTurns hwb hQ f hf off h.1))
          obtain ⟨a, ha, hlt⟩ := ht
          have hb : p < Expr.arity e := wf p hp
          refine ⟨a, ?_, hlt⟩
          show (Expr.kindIdx (Expr.comp e (castSource hv e')))[p + 1]? = some a.succ
          rw [Expr.getElem?_kindIdx_comp, List.getElem?_append_left (by rw [Expr.length_kindIdx]; exact hb)]
          exact ha
        · refine List.forall₂_map_left_iff.mpr (forall₂_imp_of_mem_left (fun p t _ ht => ?_)
            (forall₂_kindIdx_oracleTurns hwb hQ g hg _ h.2))
          obtain ⟨a, ha, hlt⟩ := ht
          refine ⟨a, ?_, hlt⟩
          show (Expr.kindIdx (Expr.comp e (castSource hv e')))[p + (1 + Expr.arity e)]? = some a.succ
          rw [← Expr.length_kindIdx e]
          refine (SymPlGH.Record.Direct.getElem?_kindIdx_append_right 0 _ _ p).trans ?_
          rw [SymPlGH.Record.Direct.kindIdx_castSource]
          exact ha
      · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE, off, h => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        simp only [Option.some.injEq, Prod.mk.injEq] at hE
        obtain ⟨rfl, rfl⟩ := hE
        have wf := wordCoords_lt ws hwb f hf
        simp only [wordCoords, oracleTurns]
        rw [arityC_eq ws hf]
        refine List.rel_append ?_ ?_
        · refine List.forall₂_map_left_iff.mpr (forall₂_imp_of_mem_left (fun p t hp ht => ?_)
            (forall₂_kindIdx_oracleTurns hwb hQ f hf off h.1))
          obtain ⟨a, ha, hlt⟩ := ht
          have hb : p < Expr.arity e := wf p hp
          refine ⟨a, ?_, hlt⟩
          show (Expr.kindIdx (Expr.tensor e e'))[p + 1]? = some a.succ
          rw [Expr.getElem?_kindIdx_tensor, List.getElem?_append_left (by rw [Expr.length_kindIdx]; exact hb)]
          exact ha
        · refine List.forall₂_map_left_iff.mpr (forall₂_imp_of_mem_left (fun p t _ ht => ?_)
            (forall₂_kindIdx_oracleTurns hwb hQ g hg _ h.2))
          obtain ⟨a, ha, hlt⟩ := ht
          refine ⟨a, ?_, hlt⟩
          show (Expr.kindIdx (Expr.tensor e e'))[p + (1 + Expr.arity e)]? = some a.succ
          rw [← Expr.length_kindIdx e]
          exact (SymPlGH.Record.Direct.getElem?_kindIdx_append_right 0 _ _ p).trans ha
      · exact absurd hE (by simp)

end Turns

/-! ## The coordinates of the turn slots are distinct -/

section Distinct

variable (X : CompressedExpansion S) (ws : WordProgram) {wp : CExpr S → List ℕ}

/-- **The coordinates of the turn slots are distinct** when those of every word node are. -/
theorem nodup_wordCoords
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (hwn : ∀ c : CExpr S, IsWordNode c → (wp c).Nodup) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      (wordCoords ws X wp c).Nodup
  | .occ _, _, _, _ => List.nodup_nil
  | .read _, _, _, _ => List.nodup_nil
  | .select _, _, _, _ => List.nodup_nil
  | .table _ _ _, _, _, _ => hwn _ trivial
  | .identity _, _, _, _ => hwn _ trivial
  | .cup _, _, _, _ => hwn _ trivial
  | .cap _, _, _, _ => hwn _ trivial
  | .comp f g, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf v' w e' pg hf hg
        have wf := wordCoords_lt ws hwb f hf
        simp only [wordCoords]
        rw [arityC_eq ws hf]
        dsimp only
        refine List.nodup_append.mpr ⟨(nodup_wordCoords hwb hwn f hf).map (fun _ _ h => by simpa using h),
          (nodup_wordCoords hwb hwn g hg).map (fun _ _ h => by simpa using h), fun a ha b hb => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
        have : x < Expr.arity e := wf x hx
        omega
      · exact absurd hE (by simp)
  | .tensor f g, E, ps, hE => by
      simp only [CExpr.expandVars] at hE
      split at hE
      · rename_i u v e pf u' v' e' pg hf hg
        have wf := wordCoords_lt ws hwb f hf
        simp only [wordCoords]
        rw [arityC_eq ws hf]
        dsimp only
        refine List.nodup_append.mpr ⟨(nodup_wordCoords hwb hwn f hf).map (fun _ _ h => by simpa using h),
          (nodup_wordCoords hwb hwn g hg).map (fun _ _ h => by simpa using h), fun a ha b hb => ?_⟩
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
        have : x < Expr.arity e := wf x hx
        omega
      · exact absurd hE (by simp)

end Distinct

/-! ## The consistent completion -/

section Completion

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) {H : Type} [Group H]

/-- The prescription of a tuple at the coordinates of the variables and a turn tuple at those of the turn slots. -/
def presOf {d : ℕ} (ps wc : List ℕ) (y τ : List (Fin d)) (i : ℕ) : Option (Fin d) :=
  if i ∈ ps then y[ps.idxOf i]? else if i ∈ wc then τ[wc.idxOf i]? else none

/-- The completion at the `j`-th position is the `j`-th entry of `y`. -/
theorem presOf_ps {d : ℕ} {ps wc : List ℕ} (y τ : List (Fin d)) (hps : ps.Nodup) {j : ℕ} (hj : j < ps.length) :
    presOf ps wc y τ ps[j] = y[j]? := by
  simp only [presOf, List.getElem_mem, ↓reduceIte, hps.idxOf_getElem]

/-- The completion at the `m`-th turn slot is the `m`-th entry of `τ`. -/
theorem presOf_wc {d : ℕ} {ps wc : List ℕ} (y τ : List (Fin d)) (hwc : wc.Nodup) (hdis : ∀ p ∈ ps, p ∉ wc)
    {m : ℕ} (hm : m < wc.length) : presOf ps wc y τ wc[m] = τ[m]? := by
  have hn : wc[m] ∉ ps := fun h => hdis _ h (List.getElem_mem hm)
  simp only [presOf, hn, ↓reduceIte, List.getElem_mem, hwc.idxOf_getElem]

/-- **A tuple of the domain of the entry and a turn tuple of slots of the readers of the word nodes have a common
labelling of the expansion, consistent at the lifts** (Lemmas 14.34, 14.36 and 14.37): the labelling reads the
tuple at the coordinates of the variables and the turn tuple at those of the turn slots. -/
theorem exists_consistent_agrees (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H)
    (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
    (B : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms)
    (readers : Fin n → ℕ) (hpos : ∀ a, 0 < readers a) {d : ℕ} (code : R.Perms ↪ Fin d) (hrL : ∀ a, readers a ≤ d)
    (X : CompressedExpansion S) (ws : WordProgram) (wp : CExpr S → List ℕ) (outP : CExpr S → H)
    (houtP : ∀ (g : CExpr S) {E : Σ u v, OExpr S u v} {qs : List ℕ},
      CExpr.expandVars X ws g = some (E, qs) → outP g = wordPerm σ E.2.1)
    (hwb : ∀ c : CExpr S, IsWordNode c → ∀ {E : Σ u v, OExpr S u v} {qs : List ℕ},
      CExpr.expandVars X ws c = some (E, qs) → ∀ p ∈ wp c, p < Expr.arity E.2.2)
    (hwn : ∀ c : CExpr S, IsWordNode c → (wp c).Nodup)
    {c : CExpr S} {e : OExpr S [] []} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    {y τ : List (Fin d)}
    (hy : RouteDom readers code (fun k ρ => R.LiftNatural laws dim σ P mat B ρ k) outP c y)
    (hτ : List.Forall₂ (fun p t => ∃ a, (Expr.kindIdx e)[p]? = some a.succ ∧ t.val < readers a)
      (wordCoords ws X wp c) τ) :
    ∃ ℓ : Expr.Labels R.Perms readers e, R.LiftConsistentNode laws dim σ P mat B act readers 1 e ℓ ∧
      Agrees code hrL e ℓ ps y ∧ Agrees code hrL e ℓ (wordCoords ws X wp c) τ := by
  classical
  have hps : ps.Nodup := (CExpr.expandVars_spec X ws c hE).1.imp (fun h => Nat.ne_of_lt h)
  have hwc : (wordCoords ws X wp c).Nodup := nodup_wordCoords X ws hwb hwn c hE
  have hdis : ∀ p ∈ ps, p ∉ wordCoords ws X wp c := disjoint_vars_wordCoords ws hwb c hE
  have hlk : (CExpr.varKinds c).length = ps.length := CExpr.length_varKinds X ws c hE
  have hly : ps.length = y.length := by rw [← hlk]; exact hy.1.symm
  have hlτ : (wordCoords ws X wp c).length = τ.length := hτ.length_eq
  have hkv := SymPlGH.Record.Direct.kindIdx_vars X ws c hE
  -- the kind of the label at the coordinate of every variable
  have hkind : ∀ j (hj : j < ps.length) (hj' : j < (CExpr.varKinds c).length),
      (Expr.kindIdx e)[ps[j]]? = some (kindCode (CExpr.varKinds c)[j]) := fun j hj hj' =>
    (List.forall₂_iff_get.mp hkv).2 j hj' hj
  -- the occurrence variables sit at coupons, at their right lifts
  have hocc : ∀ j (hj : j < ps.length), (CExpr.varKinds c)[j]? = some none →
      ∃ (k' : Fin S.coupons) (ρ' : H), (CExpr.occLifts outP 1 c)[j]? = some (some (k', ρ')) ∧
        (ps[j], k', ρ') ∈ Expr.couponLifts σ 1 e := fun j hj hk => by
    have hlo : j < (CExpr.occLifts outP 1 c).length := by
      rw [CExpr.length_occLifts, hlk]; exact hj
    have hs := (CExpr.occLifts_isSome outP 1 c j _ (List.getElem?_eq_getElem hlo)).mp hk
    obtain ⟨⟨k', ρ'⟩, ho⟩ := Option.isSome_iff_exists.mp hs
    have ho' : (CExpr.occLifts outP 1 c)[j]? = some (some (k', ρ')) := by
      rw [List.getElem?_eq_getElem hlo, ho]
    obtain ⟨p, hp, hc⟩ := occLifts_couponLifts σ X ws outP houtP c hE 1 j k' ρ' ho'
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hp
    exact ⟨k', ρ', ho', hp ▸ hc⟩
  set pres := presOf ps (wordCoords ws X wp c) y τ with hpres
  refine ⟨fillL σ code hpos act pres 1 e, ?_, ?_, ?_⟩
  · refine R.liftConsistent_fillL laws dim σ P mat B act code hpos pres 1 e fun t ht hn => ?_
    obtain ⟨-, hk0⟩ := Expr.couponLifts_spec σ 1 e t ht
    by_cases hi : t.1 ∈ ps
    · obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hi
      have hj' : j < (CExpr.varKinds c).length := by rw [hlk]; exact hj
      have hkj := hkind j hj hj'
      rw [hjt, hk0, Option.some.injEq] at hkj
      have hnone : (CExpr.varKinds c)[j] = none := by
        cases hv : (CExpr.varKinds c)[j] with
        | none => rfl
        | some a => rw [hv] at hkj; exact absurd hkj.symm (Fin.succ_ne_zero a)
      obtain ⟨k', ρ', ho, hc⟩ := hocc j hj (by rw [List.getElem?_eq_getElem hj', hnone])
      have he := Expr.couponLifts_unique σ 1 e _ hc t ht hjt
      subst he
      have hyj := hy.2.2 j k' ρ' ho hn
      show ((pres ps[j]).map (decMember code)).getD 1 = 1
      rw [hpres, presOf_ps y τ hps hj, hyj]
      simp [decMember_code]
    · have hnw : t.1 ∉ wordCoords ws X wp c := fun hw => by
        obtain ⟨m, hm, hmt⟩ := List.getElem_of_mem hw
        obtain ⟨a, ha, -⟩ := (List.forall₂_iff_get.mp hτ).2 m hm (by rw [← hlτ]; exact hm)
        simp only [List.get_eq_getElem, hmt, hk0, Option.some.injEq] at ha
        exact Fin.succ_ne_zero a ha.symm
      simp [hpres, presOf, hi, hnw]
  · refine List.forall₂_iff_get.mpr ⟨hly, fun j hj hj' => ?_⟩
    simp only [List.get_eq_getElem]
    have hjk : j < (CExpr.varKinds c).length := by rw [hlk]; exact hj
    have hpj : pres ps[j] = some y[j] := by rw [hpres, presOf_ps y τ hps hj, List.getElem?_eq_getElem hj']
    have hdec := hy.2.1 j _ y[j] (List.getElem?_eq_getElem hjk) (List.getElem?_eq_getElem hj')
    cases hk : (CExpr.varKinds c)[j] with
    | none =>
        obtain ⟨k', ρ', -, hc⟩ := hocc j hj (by rw [List.getElem?_eq_getElem hjk, hk])
        have hc' := getElem?_encode_fillL_coupon σ code hpos act hrL pres 1 e _ hc
        dsimp only at hc'
        rw [hc', hpj]
        rw [hk] at hdec
        obtain ⟨g, hg⟩ := hdec
        simp [← hg, decMember_code]
    | some a =>
        have hka := hkind j hj hjk
        rw [hk] at hka
        rw [getElem?_encode_fillL_reader σ code hpos act hrL pres 1 e _ a hka, hpj]
        rw [hk] at hdec
        have hlt : y[j].val < readers a := hdec
        simp only [Option.map_some, Option.getD_some, decSlot, hlt, ↓reduceDIte, Option.some.injEq]
        exact Fin.ext rfl
  · refine List.forall₂_iff_get.mpr ⟨hlτ, fun m hm hm' => ?_⟩
    simp only [List.get_eq_getElem]
    obtain ⟨a, ha, hlt⟩ := (List.forall₂_iff_get.mp hτ).2 m hm hm'
    simp only [List.get_eq_getElem] at ha hlt
    have hpm : pres (wordCoords ws X wp c)[m] = some τ[m] := by
      rw [hpres, presOf_wc y τ hwc hdis hm, List.getElem?_eq_getElem hm']
    rw [getElem?_encode_fillL_reader σ code hpos act hrL pres 1 e _ a ha, hpm]
    simp only [Option.map_some, Option.getD_some, decSlot, hlt, ↓reduceDIte, Option.some.injEq]
    exact Fin.ext rfl

end Completion

end SymPlGH.Evaluation.Odd.Record
